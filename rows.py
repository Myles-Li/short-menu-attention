"""Single-query calibration with free logits, using the standard GPT-NeoX model."""
import os
for key in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[key]="1"
import re,sys
from fetch import ROOT,pythia,books
import numpy as np
import torch
from tokenizers import Tokenizer
from transformers import AutoModelForCausalLM
from scipy.special import softmax,logsumexp
from scipy.optimize import minimize

torch.set_num_threads(1)
tok=Tokenizer.from_file(str(pythia/"tokenizer.json"))
model=AutoModelForCausalLM.from_pretrained(pythia,attn_implementation="eager",
          torch_dtype=torch.float64,local_files_only=True).eval()
vocab=[
"red blue green yellow black white orange purple open close walk read write drive run listen",
"apple train window music house flower river sky January February March April May June July August",
"A B C D E F G H January February March April May June July August"]
def sequence(j,natural):
    if natural:
        raw=(ROOT/f"{books[j]}.txt").read_bytes().decode("utf-8-sig").split("*** START OF")[-1]
        u=len(raw)//3
        s=" ".join(re.sub("[^ -~]"," ",raw[u:u+3000]).split())
        return tok.encode(s,add_special_tokens=False).ids[:256]
    ids=[tok.token_to_id("Ġ"+word) for word in vocab[j].split()]
    return np.random.default_rng(308+j).choice(ids,256).tolist()
def tv(p,q):
    return np.abs(p-q).sum(axis=-1)/2
def restrict(arr):
    return arr/arr.sum(-1,keepdims=True)
extended="--extend" in sys.argv
def trial(A,m,key,task):
    limit=20000 if extended else (450 if task=='book' else 270)
    rng=np.random.default_rng(key)
    n=A.shape[-1]
    J=np.stack([rng.permutation(n) for _ in range(40)]).reshape(-1,m)
    split=32*n//m
    train=J[:split]
    target=restrict(A[:,J]).mean(0)
    t=target[:split]
    def objective(b):
        v=b[train]
        lp=v-logsumexp(v,axis=1,keepdims=True)
        grad=np.bincount(train.flatten(),(np.exp(lp)-t).flatten(),minlength=n)
        return np.sum(t*(np.log(t)-lp))/split,grad/split
    sol=minimize(objective,np.zeros(n),jac=True,method="L-BFGS-B",
        options={"ftol":1e-13,"gtol":1e-10,"maxiter":limit})
    P=A.mean(0)
    Q=softmax(sol.x)
    held=tv(target[split:],restrict(Q[J[split:]])).mean()
    loss=np.sort(P)[-8:].sum()-P[Q.argsort()[-8:]].sum()
    return held,tv(P,Q),loss,int(P.argmax()!=Q.argmax()),abs(sol.jac).max(),int(sol.success)
with torch.inference_mode():
    for task in ["book","random"]:
        out={16:[],64:[]}
        for j in range(3):
            ids=torch.tensor([sequence(j,task=="book")])
            A=model.gpt_neox(ids,use_cache=False,output_attentions=True).attentions
            for l,row in enumerate(A):
                for m in out:
                    key=(39087 if task=="book" else 17085)+30*j+l
                    out[m].append(trial(row[0,:,-1].numpy(),m,key,task))
        for m,rows in out.items():
            a=np.array(rows)
            print(task,m,"avg held TV, full TV, top-8 loss",*["%.8f"%x for x in a.mean(0)[:3]],
                "flips",int(a[:,3].sum()),"max grad %.6g"%a[:,4].max(),
                "converged",int(a[:,5].sum()),"of",len(a),flush=True)
