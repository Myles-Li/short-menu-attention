"""Compare a low-gap expansion rule to budget-matched randomized expansion."""
import csv,sys,statistics as st
from pathlib import Path
from itertools import groupby
from collections import defaultdict
src=Path(sys.argv[1] if len(sys.argv)>1 else 'results')
groups=defaultdict(lambda:defaultdict(dict))
for row in csv.DictReader((src/'rows.csv').open()):
    if row['task']=='book':
        key=tuple(row[c] for c in ('model','n','seed'))
        groups[key][row['book'],row['row']][row['method']]=row
def f(r,t,k):return float(r[t][k])
def mean(g,t,k):return st.mean(f(r,t,k) for r in g)
def control(g,k):
    p=sum(f(r,'expand','keys')>f(r,'short','keys') for r in g)/len(g)
    return p*mean(g,'double',k)+(1-p)*mean(g,'short',k)
for k in ['keys','mass','relative_output','nll','hit']:
    rows=[list(g.values()) for g in groups.values()]
    print(k,'gap / uniform / short', *['%.7f'%st.mean(func(g) for g in rows) for func in
        [lambda g:mean(g,'expand',k),lambda g:control(g,k),lambda g:mean(g,'short',k)]])
    if k=='keys':assert all(abs(mean(g,'expand',k)-control(g,k))<1e-9 for g in rows)
    if k in ['mass','nll']:
        print("  paired differences across cells",*[round(mean(g,'expand',k)-control(g,k),6) for g in rows])
print("max absolute anchor vs full regret difference",max(abs(f(r,'long','regret')-f(r,'anchor','regret')) for a in groups.values() for r in a.values()))
print("regret by gap half, split at .02")
for high in (False,True):
    g=[r for a in groups.values() for r in a.values() if (f(r,"short","gap")>=.02)==high]
    print(high,len(g),mean(g,'short','regret'))
print("fixed vs mass-corrected")
allrows=[r for a in groups.values() for r in a.values()]
print(st.mean(f(r,'corrected','regret')-f(r,'fixed','regret') for r in allrows))
for method in ('short','jump','long','sample','fixed','corrected','compress'):
    print(method,'TV',mean(allrows,method,'tv'))
