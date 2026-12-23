"""Recompute finite checks and the printed reports. Run from the package root."""
from pathlib import Path
import hashlib, subprocess, sys, csv, json, math, re
from statistics import mean
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def check_manifest():
    paths=set()
    for row in Path("SHA256SUMS").read_text(encoding="utf-8").splitlines():
        code,path=row.split("  ",1)
        assert re.fullmatch(r"(?:results/)?[.a-zA-Z0-9_+-]+",path) and Path(path).name not in ("","..")
        assert path not in paths and path!="SHA256SUMS",path
        paths.add(path)
        assert sha(path)==code, path
    assert len(paths)==59 and {"paper.pdf","paper.tex","paper.typ","build.py","check_pdf.py","fetch_style.py","audit.py","results/rows.csv"}<=paths
    print(len(paths),"artifact digests verified")
def compare(cmd,report):
    actual=subprocess.check_output([sys.executable,"-B",*cmd.split()],text=True)
    def canonical(text):return [r.rstrip() for r in text.splitlines() if r.strip()]
    assert canonical(actual)==canonical((Path("results")/report).read_text()),cmd
    print(cmd,"OK")
def check_data():
    from fetch import ROOT,pythia,smol
    files=Path("results/inputs.txt").read_text().splitlines()
    for line in files:
        folder,f,size,digest=line.split()
        p={"data":ROOT,"smol":smol,"pythia":pythia}[folder]/f
        assert p.stat().st_size==int(size) and sha(p)==digest, "Changed input "+f
    print(len(files),"input digests verified")
def verify(src):
    with (src/"rows.csv").open() as f:
        rows=list(csv.DictReader(f))
    fits=[json.loads(line) for line in (src/"fit.jsonl").read_text().splitlines()]
    expected={(model,n,seed) for model in ("pythia","smol") for n in (256,1024) for seed in (71,202)}
    assert len(fits)==8 and {(r["model"],r["n"],r["seed"]) for r in fits}==expected
    assert len(rows)==4320
    keys="model n seed book row task".split()
    blocks={}
    for r in rows:
        key=tuple(r[k] for k in keys)
        assert r["method"] not in blocks.setdefault(key,{})
        blocks[key][r["method"]]=r
    assert len(blocks)==288
    delta=[]
    for k,B in blocks.items():
        assert set(B)==set("short jump long fixed corrected anchor sample compress recent sink oracle fallback expand double oracle2".split())
        assert (k[0],int(k[1]),int(k[2])) in expected
        assert k[-1] in ("book","copy")
        assert all(len({r[field] for r in B.values()})==1 for field in ("target","dense_nll","dense_hit","dense_forced"))
        gap=float(B["short"]["gap"])
        fallback=B["sink" if gap<.02 else "short"]
        extra=B["double" if gap<.02 else "short"]
        for key in ("keys","mass","hit","nll"):
            assert B["fallback"][key]==fallback[key] and B["expand"][key]==extra[key],(k,key)
        for r in B.values():
            twice=r["method"] in ("double","oracle2") or (r["method"]=="expand" and gap<.02)
            assert int(r["keys"])==int(k[1])//32*(2 if twice else 1)
            assert -1e-10<=float(r["mass"])<=1+1e-10
            assert float(r["regret"])>=-1e-10
            assert math.isfinite(float(r["nll"]))
            comp=B["oracle" if int(r["keys"])==int(k[1])//32 else "oracle2"]
            assert r["keys"]==comp["keys"]
            assert abs(float(r["regret"])+float(r["mass"])-float(comp["mass"]))<1e-9
        if k[-1]=="book":
            delta.append(float(B["jump"]["mass"])-float(B["short"]["mass"]))
        assert B["anchor"]["mass"]==B["long"]["mass"]
        assert B["anchor"]["nll"]==B["long"]["nll"]
    assert len(delta)==192
    print("Book jump minus short mass",round(mean(delta),7))
    assert all(q['max_dense']<.001 and q['max_anchor']<1e-10 for q in fits)
    assert all(q[name][4] for q in fits for name in ("short","jump","sample","long","anchor","fixed","corrected"))
    print(len(rows),"selection rows checked")
if __name__=="__main__":
    if not __debug__:raise RuntimeError("Assertions must be enabled")
    check_manifest()
    for x in ["check","pairs","five","stress","budget","summarize","paired"]:
        compare(x+".py",("summary" if x=="summarize" else x)+".txt")
    verify(Path("results"))
    if "--inputs" in sys.argv:check_data()
    if "--run" in sys.argv:
        q=Path(sys.argv[sys.argv.index("--run")+1])
        verify(q)
        print("CSV identical to archived bytes:",sha(q/"rows.csv")==sha("results/rows.csv"))
