"""Read stored raw predictions. No dependencies beyond Python 3."""
import csv,json,sys,statistics as st
from pathlib import Path
root=Path(sys.argv[1] if len(sys.argv)>1 else "results")
rows=list(csv.DictReader((root/"rows.csv").open()))
fits=[json.loads(s) for s in (root/"fit.jsonl").read_text().splitlines()]
assert len(rows)==8*36*15 and len(fits)==8
def avg(t,k):return st.mean(float(r[k]) for r in t)
def get(task,m):return [r for r in rows if r['task']==task and r['method']==m]
print('method    book regret / retained / average k / rel.output / nll / hit / copy hit / copy binary')
for m in dict.fromkeys(r['method'] for r in rows):
    t=get("book",m)
    u=get("copy",m)
    print(f"{m:10}",*(f"{z:.6f}" for z in [avg(t,k) for k in "regret mass keys relative_output nll hit".split()]+[avg(u,'hit'),avg(u,'forced')]))
print("dense",avg(t,"dense_nll"),avg(t,"dense_hit"),avg(u,"dense_hit"),avg(u,"dense_forced"))
for model in ['pythia','smol']:
    for n in ['256','1024']:
        print(model,n)
        for m in ['short','jump','compress','sample','fixed','corrected','long','sink','oracle']:
            t=[r for r in get("book",m) if r["model"]==model and r["n"]==n]
            print(m,*(f"{z:.5f}" for z in [avg(t,k) for k in ("regret","nll","dense_nll")]))
def identity(r):return tuple(r[k] for k in ("model","n","seed","book","row","task"))
a={identity(r):r for r in get("book","short")}
for m in ["sample","long","jump","compress","corrected","sink","fallback","expand","oracle"]:
    t=get("book",m)
    assert all(float(r["regret"])>=-1e-9 for r in t)
    def diff(r,k):return float(r[k])-float(a[identity(r)][k])
    def win(t,k):return sum(diff(r,k)<-1e-7 for r in t)
    def lose(t,k):return sum(diff(r,k)>1e-7 for r in t)
    def leave(i):return st.mean(diff(r,"regret") for r in t if r["book"]!=i)
    loo=[leave(i) for i in set(r["book"] for r in t)]
    print(m,'vs short win/lose by regret, NLL, regret range dropping one book',win(t,"regret"),lose(t,"regret"),win(t,"nll"),lose(t,"nll"),min(loo),max(loo))
    worst=max(t,key=lambda r:diff(r,'regret'))
    print("worst",identity(worst),diff(worst,'regret'))
print("short gap <.02",sum(float(r["gap"])<.02 for r in a.values()),len(a))
print("dense replay max",max(r["max_dense"] for r in fits))
print("anchor max",max(r["max_anchor"] for r in fits))
for k in ("mismatch","times"):
    fields=range(3) if k=="mismatch" else fits[0][k].keys()
    print(k,{j:round(st.mean(r[k][j] for r in fits),7) for j in fields})
for m in ['short','jump','sample','fixed','corrected','long','anchor']:
    print(m,'max gradient, converged',max(r[m][3] for r in fits),sum(r[m][4] for r in fits))
print("total wall",sum(r["wall"] for r in fits))
