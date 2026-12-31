import os,sys
from data import *
from z3 import Int,Solver,Sum,sat
def lcert(n,i,S,need=None):
    A=[x for x in S if x>>i&1];B=[x for x in S if not x>>i&1]
    if not A or not B: return None
    v={x:Int('v%d'%x) for x in A+B};s=Solver()
    for x in v: s.add(v[x]>=0)
    s.add(Sum([v[x] for x in A])==Sum([v[x] for x in B]),Sum([v[x] for x in A])>=1,Sum([v[x] for x in A])<=12)
    for j in range(n):
        if j!=i: s.add(Sum([v[x] for x in A if x>>j&1]+[0])==Sum([v[x] for x in B if x>>j&1]+[0]))
    if need: s.add(Sum([v[x] for x in v if x in need])>=1)
    if s.check()!=sat: return None
    m=s.model();g=lambda L:[x for x in L for _ in range(m[v[x]].as_long())]
    return i,g(A),g(B)
def fmt(c): return f"({c[0]}, {c[1]}, {c[2]})"
for n in 2,3,4,5:
    L=load(n);L=[r for r in L if r[1]=='sym']+[r for r in L if r[1]!='sym'];mk=lambda S:sum(1<<x for x in S)
    idx={}
    for S,*_ in L:
        for p in itertools.permutations(range(n)):
            for f in range(1<<n): idx.setdefault(mk([act(n,p,f,x) for x in S]),(mk(S),list(p),f))
    o=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'Hopfield',f'Data{n}.lean'),'w')
    o.write(f"import Hopfield.Classify\n\n/-! Data for {n} neurons, written by gen.py. Nothing here is trusted: the kernel checks it. -/\n\nnamespace Hopfield\n\n")
    ex=[r for r in L if r[1]=='sym'];no=[r for r in L if r[1]!='sym']
    for k,(S,_,h,w) in enumerate(ex): o.write(f"def line{n}_{k} : Line := ({mk(S)}, {h}, {w})\n")
    o.write(f"\n/-- One set per class, as a mask, with integer biases and symmetric weights that realize it exactly. -/\ndef lines{n} : List Line := [\n  "+", ".join(f"line{n}_{k}" for k in range(len(ex)))+"]\n\n")
    for S,_,h,w in no:
        for x in range(1<<n):
            if x in S: continue
            cs=[lcert(n,i,S+[x^(1<<i)],S) for i in range(n)]
            if all(cs): break
        else: raise SystemExit('no x')
        print('nonexact',S,x,cs)
        o.write(f"/-- The class that is storable but not exact: mask, biases, weights. -/\ndef extra{n} : Line :=\n  ({mk(S)}, {h}, {w})\n\n/-- Certificates: the state {x} is forced to be stable. -/\ndef forced{n} : List Cert := [{', '.join(map(fmt,cs))}]\n\n")
    names=[];mx=0
    pass
    rows=[]
    for S,*_ in L:
        r=[]
        for y in range(1<<n):
            if y in S: r.append("bad (0, [], [])");continue
            T=mk(S)|1<<y
            if T in idx: m,p,f=idx[T];r.append(f"move {m} {p} {f}")
            else:
                c=cert(n,S+[y]) or next(c for c in (lcert(n,i,S+[y]) for i in range(n)) if c)
                mx=max(mx,len(c[1]));r.append("bad "+fmt(c))
        rows.append(f"  ({mk(S)}, [\n    "+",\n    ".join(r)+"])")
    o.write("".join(f"open Row in\ndef row{n}_{k} : ℕ × List Row :=\n{r}\n\n" for k,r in enumerate(rows))+f"/-- For each listed set and each state: what happens when the state is added. -/\ndef table{n} : List (ℕ × List Row) := [\n  "+", ".join(f"row{n}_{k}" for k in range(len(rows)))+"]\n\nend Hopfield\n");print(n,len(L),'max cert',mx)
