"""Download public input files. No model code or credentials."""
import hashlib, requests, os, sys
from pathlib import Path
ROOT = Path(os.environ.get("MENU_DATA","data"))
files = ["config.json","model.safetensors","tokenizer.json"]
smol = Path(os.environ.get("MENU_SMOL",ROOT/"smol"))
pythia = ROOT/"pythia"
urls = {
 "pythia":"EleutherAI/pythia-14m/resolve/cf967c0a9a04383db6f7b1108d86b2962634b4ac",
 "smol":"HuggingFaceTB/SmolLM2-135M/resolve/93efa2f097d58c2a74874c7e644dbc9b0cee75a2"}
books=[11,1342,1661,35,84,74,98,120,2701,174,1260,1400]
def obtain(dst,url):
    dst.parent.mkdir(exist_ok=True,parents=True)
    if not dst.exists():
        for i in range(3):
            try:
                r=requests.get(url,timeout=60)
                r.raise_for_status()
                assert r.status_code==200
                dst.write_bytes(r.content)
                break
            except Exception:
                if i==2: raise
    print(dst.parent.name,dst.name,dst.stat().st_size,hashlib.sha256(dst.read_bytes()).hexdigest(),flush=True)
if __name__=="__main__":
    for model,path in [("pythia",pythia),("smol",smol)]:
        for f in files:
            obtain(path/f,f"https://huggingface.co/{urls[model]}/{f}")
    for i in books:
        obtain(ROOT/f"{i}.txt",f"https://www.gutenberg.org/cache/epub/{i}/pg{i}.txt")
