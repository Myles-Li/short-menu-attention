"""CPU replay of final-layer selection with no teacher features at ranking time."""
import os
for key in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[key]="1"
import time, json, math, sys, hashlib, re, csv
from pathlib import Path
from collections import defaultdict
import torch as th
from tokenizers import Tokenizer
import numpy as np
from scipy.special import softmax,log_softmax
from scipy.optimize import minimize
from transformers import AutoModelForCausalLM
from fetch import ROOT,books,pythia,smol
th.set_num_threads(2)
out=Path(os.environ.get("MENU_OUT","run"))
out.mkdir(exist_ok=True,parents=True)
norm=lambda x:x/x.sum(axis=-1,keepdims=True)
def tv(x,y):return abs(x-y).sum(-1)/2
def top(x,k):return np.argsort(-x,kind="stable")[:k]
def features(h,tok,pos):
    # Access only 16 residual coordinates per key and token/position metadata.
    u=h[:,:16].astype(float)
    size=np.linalg.norm(u,axis=1).clip(1e-8)
    w=u/size[:,None]
    r=pos[-1]-pos
    return np.column_stack([np.log1p(r),1/(1+r),r==0,np.arange(len(r))==0,
        tok==tok[-1],np.log(size),w@w[-1],w,w*w[-1]])
def fit(samples):
    X,Y=map(np.stack,zip(*samples))
    def loss(b):
        L=log_softmax(X@b,axis=1)
        return (-(L*Y).sum()/len(Y)+.001*(b@b),
                np.einsum('ij,ijk->k',np.exp(L)-Y,X)/len(Y)+.002*b)
    r=minimize(loss,np.zeros(X.shape[2]),jac=True,method="L-BFGS-B",
               options=dict(maxiter=200,ftol=1e-12,gtol=1e-7))
    return r.x,[len(Y),Y.size,r.nit,float(abs(r.jac).max()),r.success,
                float(r.fun-.001*(r.x@r.x)+np.mean((Y*np.log(Y.clip(1e-100))).sum(1)))]
def text(i):
    return (ROOT/f"{i}.txt").read_text(encoding="utf-8-sig").split("*** START OF")[-1]
def load(path):
    return AutoModelForCausalLM.from_pretrained(path,local_files_only=True,
       attn_implementation="eager",torch_dtype=th.float32).eval()
def load_tokens(path):
    tok=Tokenizer.from_file(str(path/"tokenizer.json"))
    enc=lambda s:tok.encode(s,add_special_tokens=False).ids
    ids={i:np.array(enc(text(i)[len(text(i))//4:][:60000])) for i in books}
    return enc,ids
@th.inference_mode()
def run(path,n,seed=71,quick=False):
    enc,ids=load_tokens(path)
    neo=path==pythia
    model_name="pythia" if neo else "smol"
    model=load(path)
    trunk=model.gpt_neox if neo else model.model
    block=trunk.layers[-1]
    att=block.attention if neo else block.self_attn
    head=model.get_output_embeddings()
    H=model.config.num_attention_heads
    log={"model":model_name,"n":n,"seed":seed}
    times=defaultdict(float)
    def forward(seq,pos,tag):
        ts=time.perf_counter()
        o=trunk(th.tensor(seq)[None],position_ids=th.tensor(pos)[None],
          use_cache=False,output_attentions=True,output_hidden_states=True)
        h=o.hidden_states[-2][0]
        P=o.attentions[-1][0,:,-1].double().numpy()
        full=o.last_hidden_state[0,-1].clone()
        times[tag]+=time.perf_counter()-ts
        return h,norm(P),full
    def replay(h,P,full,sel,y):
        z=block.input_layernorm(h)
        if neo:
            v=att.query_key_value(z).reshape(n,H,3,-1)[:,:,2,:]
            project=att.dense
        else:
            g=model.config.num_key_value_heads
            v=att.v_proj(z).reshape(n,g,-1).repeat_interleave(H//g,dim=1)
            project=att.o_proj
        # Replay all masks including the dense control in one batch.
        W=np.zeros((1+len(sel),H,n))
        W[0]=P
        for row,J in zip(W[1:],sel.values()):row[:,J]=norm(P[:,J])
        A=project(th.einsum("bhn,nhd->bhd",th.tensor(W,dtype=v.dtype),v).flatten(1))
        if neo:
            u=trunk.final_layer_norm(h[-1]+A+block.mlp(block.post_attention_layernorm(h[-1])))
        else:
            x=h[-1]+A
            u=trunk.norm(x+block.mlp(block.post_attention_layernorm(x)))
        err=float((u[0]-full).abs().max())
        assert err < 0.001,(err,path)
        lp=th.log_softmax(head(u).double(),-1)
        pair=[enc(" red")[0],enc(" blue")[0]]
        forced=(th.tensor(pair)[lp[:,pair].argmax(-1)]==y).int().tolist()
        return err,forced,(-lp[:,y]).tolist(),(lp.argmax(-1)==y).int().tolist(),(
           (A-A[0]).norm(dim=1)/A[0].norm().clamp_min(1e-12)).tolist()
    m=n//8
    k=n//32
    pos=np.arange(n)
    short=np.arange(m)
    rng=np.random.default_rng(seed)
    data=defaultdict(list)
    anchors=[]
    mism=[]
    train=[(i,j) for i in books[:6] for j in range(8)]
    if quick: train=train[:8]
    sample=set(rng.choice(len(train),len(train)//8,replace=False))
    log["draw"]=sorted(map(int,sample))
    for z,(i,j) in enumerate(train):
        seq=ids[i][j*n:(j+1)*n]
        hs,Ps,_=forward(seq[-m:],short,"short")
        data["short"].append((features(hs.numpy(),seq[-m:],short),Ps.mean(0)))
        skip=short+(short>=m//2)*(n-m)
        hj,Pj,_=forward(seq[-m:],skip,"jump")
        data["jump"].append((features(hj.numpy(),seq[-m:],skip),Pj.mean(0)))
        start=time.perf_counter()
        h,P,_=forward(seq,pos,"long")
        if z in sample:times["sample_subset"]+=time.perf_counter()-start
        X=features(h.numpy(),seq,pos)
        p=P.mean(0)
        data["long"].append((X,p))
        if z in sample:data["sample"].append((X,p))
        J=np.r_[rng.choice(n-1,m-1,replace=False),n-1]
        local=norm(P[:,J])
        data["fixed"].append((X[J],local.mean(0)))
        data["corrected"].append((X[J],norm((local*P[:,J].sum(1,keepdims=True)).mean(0))))
        mism.append([tv(local.mean(0),norm(p[J])),tv(Ps.mean(0),norm(P[:,-m:]).mean(0)),
                     tv(data["corrected"][-1][1],norm(p[J]))])
        # All keys + repeated anchor. Account for the repeated visits.
        ratio=np.ones_like(P)
        a=n-1
        for L in np.array_split(np.arange(n-1),math.ceil((n-1)/(m-1))):
            Z=norm(P[:,np.r_[L,a]])
            assert Z[:,-1].min()>0
            ratio[:,L]=Z[:,:-1]/Z[:,-1:]
        pa=norm(ratio).mean(0)
        anchors.append(max(abs(pa-p)))
        data["anchor"].append((X,pa))
    log["max_anchor"]=float(max(anchors))
    log["mismatch"]=np.mean(mism,axis=0).tolist()
    coef={}
    for name,d in data.items():
        st=time.perf_counter()
        coef[name],log[name]=fit(d)
        times["fit_"+name]=time.perf_counter()-st
    assert max(anchors)<1e-10 and max(np.array(mism)[:,2])<1e-10
    rows=[]
    tests=[(i,j,None) for i in books[6:] for j in range(4)]
    # Counterfactual value copy, token-level exact next token.
    tests += [(i,j,int((j+i)%2)) for i in books[6:] for j in range(2)]
    if quick:tests=[tests[0],tests[-1]]
    log["max_dense"]=0.
    for i,j,flag in tests:
        seq=ids[i][j*n:(j+1)*n].copy()
        y=int(ids[i][(j+1)*n])
        if flag is not None:
            a=enc(" The secret color is")
            distract=enc(" The other color is")
            seq[n//2:n//2+len(distract)+1]=distract+[enc([" blue"," red"][flag])[0]]
            y=enc([" red"," blue"][flag])[0]
            seq[n//8:n//8+len(a)+1]=a+[y]
            seq[-len(a):]=a
        h,P,full=forward(seq,pos,"test")
        p=P.mean(0)
        scores={}
        for name,b in {**coef,"compress":coef["short"]}.items():
            st=time.perf_counter()
            X=features(h.numpy(),seq,pos/8 if name=="compress" else pos)
            scores[name]=X@b
            times["rank_"+name]+=time.perf_counter()-st
        scores["recent"] = pos.astype(float)
        scores["sink"] = pos.astype(float)
        scores["sink"][0]=n
        scores["oracle"]=np.log(p)
        sel={}
        gaps={}
        for name,s in scores.items():
            st=time.perf_counter()
            J=top(s,k+1)
            sel[name]=J[:k]
            gaps[name]=s[J[k-1]]-s[J[k]]
            times["rank_"+name]+=time.perf_counter()-st
        sel["fallback"]=sel["sink"] if gaps["short"]<.02 else sel["short"]
        sel["expand"]=top(scores["short"],2*k if gaps["short"]<.02 else k)
        sel["double"]=top(scores["short"],2*k)
        sel["oracle2"]=top(p,2*k)
        err,forced,nll,hit,output=replay(h,P,full,sel,y)
        log["max_dense"]=max(err,log["max_dense"])
        for ix,(name,J) in enumerate(sel.items(),1):
            gap=gaps.get(name,gaps["short"])
            rows.append([model_name,n,seed,i,j,"copy" if flag!=None else "book",y,name,len(J),
                float(p[top(p,len(J))].sum()-p[J].sum()),float(p[J].sum()),gap,output[ix],
                nll[ix],nll[0],hit[ix],hit[0],forced[ix],forced[0],float(tv(softmax(scores[name]),p)) if name in coef or name=="compress" else ""])
    log["times"]=dict(times)
    return rows,log
if __name__=="__main__":
    quick="--quick" in sys.argv
    with (out/"rows.csv").open("w",newline="") as f,(out/"fit.jsonl").open("w") as g:
        writer=csv.writer(f)
        writer.writerow("model n seed book row task target method keys regret mass gap relative_output nll dense_nll hit dense_hit forced dense_forced tv".split())
        for path in [pythia,smol]:
            for n in ([256] if quick else [256,1024]):
                for seed in ([71] if quick else [71,202]):
                    start=time.perf_counter()
                    rows,log=run(path,n,seed,quick)
                    log["wall"]=time.perf_counter()-start
                    writer.writerows(rows)
                    print(json.dumps(log),file=g,flush=True)
                    f.flush()
                    print(log["model"],n,seed,log["wall"],log["max_dense"],flush=True)
