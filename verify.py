#!/usr/bin/env python3
"""Stand-alone verification of classes.txt (python3, numpy, scipy).
Floating-point LPs only suggest certificates: every conclusion is re-checked in integers or fractions.
usage: verify.py n [part/parts] [file]     (n=6: run the 4 parts 0/4 .. 3/4; fixed seed 20261230)"""
import sys,itertools,random
if not __debug__: raise SystemExit('do not run with -O')
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import linprog
n=int(sys.argv[1]);a,b=map(int,(sys.argv[2] if len(sys.argv)>2 else '0/1').split('/'));N=1<<n
sg=lambda x,i:1 if x>>i&1 else -1
bits=lambda m:[x for x in range(N) if m>>x&1]
L=[]
for l in open(sys.argv[3] if len(sys.argv)>3 else 'classes.txt'):
    if l[0]=='#' or int(l.split()[0])!=n: continue
    g,d=l.split('|');_,m,st,h=g.split()
    L.append((int(m),st,list(map(int,h.split(','))),{(int(i),int(j)):int(w) for i,j,w in(t.split(':') for t in d.split())}))
# --- 1. realizations, integer arithmetic
def matrix(h,W):
    w=[[0]*n for _ in range(n)]
    for (i,j),q in W.items(): assert i!=j and 0<=i<n and 0<=j<n; w[i][j]=q
    return w
def stable_set(h,w): # strictly stable states; exact=False if some other state has no strictly unstable neuron
    F=0;exact=True
    for x in range(N):
        s=[sg(x,i) for i in range(n)];f=[s[i]*(h[i]+sum(w[i][j]*s[j] for j in range(n))) for i in range(n)]
        if min(f)>0:F|=1<<x
        elif min(f)==0:exact=False
    return F,exact
count={'sym':0,'asym':0,'none':0};diff=[]
for m,st,h,W in L:
    if st!='asym':
        assert all(i<j for i,j in W);W={**W,**{(j,i):q for (i,j),q in W.items()}}
    F,e=stable_set(h,matrix(h,W))
    if st=='none': assert F&m==m and (F!=m or not e)
    else: assert F==m and e
    count[st]+=1
    if st!='sym':diff.append((m,st))
if n==6: # the 2 'asym' classes are storable (not exactly) with symmetric weights
    vu=set()
    for l in open('storable_not_exact.txt'):
        g,d=l.split('|');_,m,_,h=g.split();m=int(m);W={(int(i),int(j)):int(w) for i,j,w in(t.split(':') for t in d.split())};assert all(i<j for i,j in W)
        F,e=stable_set(list(map(int,h.split(','))),matrix(list(map(int,h.split(','))),{**W,**{(j,i):q for (i,j),q in W.items()}}))
        assert F&m==m;vu.add(m)
    assert vu=={m for m,s in diff if s=='asym'}
# --- 2. canonical form (independent of enumerate.cpp): move an element of S to 0, then minimum over permutations
PERM=np.array(list(itertools.permutations(range(n))))
TAB=np.zeros((len(PERM),N),np.int64)
for i in range(n): TAB+=((np.arange(N)[None,:]>>i)&1)<<PERM[:,[i]]
def canon(S):
    S=np.array(S);best=None
    for x in S:
        T=np.sort(TAB[:,S^x],axis=1);key=T[np.lexsort(T.T[::-1])[0]].tobytes()
        if best is None or key<best:best=key
    return best
C={canon(bits(m)):st for m,st,_,_ in L};assert len(C)==len(L)
# --- 3. completeness: S+y is either in the list or not storable (intersecting convex hulls, exact)
def exact(A,sup,nz): # nonnegative combination of rows A[sup] equal to zero, with positive total weight on nz; exact elimination
    M=[[Q(int(A[k][c])) for k in sup] for c in range(len(A[0]))];r=0;piv=[]
    for c in range(len(sup)):
        p=next((i for i in range(r,len(M)) if M[i][c]),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r];d=M[r][c];M[r]=[v/d for v in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]:
                q=M[i][c];M[i]=[u-q*v for u,v in zip(M[i],M[r])]
        piv.append(c);r+=1
    lib=[c for c in range(len(sup)) if c not in piv]
    if len(lib)!=1: return None
    v=[Q(0)]*len(sup);v[lib[0]]=Q(1)
    for i,c in enumerate(piv): v[c]=-M[i][lib[0]]
    if all(q<=0 for q in v): v=[-q for q in v]
    if any(q<0 for q in v): return None
    assert all(sum(q*int(A[k][c]) for q,k in zip(v,sup))==0 for c in range(len(A[0])))
    return dict(zip(sup,v)) if sum(q for q,k in zip(v,sup) if nz[k])>0 else None
def farkas(A,nz):
    """A[k].w>0 if nz[k], >=0 otherwise: exact infeasibility certificate, or None if the LP finds none"""
    A=np.array(A);E=np.vstack([A.T,np.array(nz,float)]);z=np.zeros(len(E));z[-1]=1
    for c in (np.zeros(len(A)),np.ones(len(A)),np.random.default_rng(1).random(len(A))):
        r=linprog(c,A_eq=E,b_eq=z,bounds=(0,None),method='highs-ds')
        if r.status==2: return None
        if r.status==0:
            v=exact(A,[k for k in range(len(A)) if r.x[k]>1e-9],nz)
            if v: return v
    raise SystemExit('exact certificate not found')
memo={}
def inseparable(P,M):
    k=(P,M)
    if k not in memo:
        s={}
        for u,v in itertools.combinations(P,2): s.setdefault(tuple(p+q for p,q in zip(u,v)),1)
        memo[k]=any(tuple(p+q for p,q in zip(u,v)) in s for u,v in itertools.combinations(M,2)) or \
          (bool(P) and bool(M) and farkas([list(p)+[1] for p in P]+[[-t for t in q]+[-1] for q in M],[1]*(len(P)+len(M))) is not None)
    return memo[k]
V=[tuple(sg(x,i) for i in range(n)) for x in range(N)]
def not_storable(S):
    for i in range(n):
        P=tuple(V[x][:i]+V[x][i+1:] for x in S if x>>i&1);M=tuple(V[x][:i]+V[x][i+1:] for x in S if not x>>i&1)
        if inseparable(P,M): return True
    return False
inside=outside=0
for m,_,_,_ in L[a::b]:
    S=bits(m)
    for y in range(N):
        if m>>y&1 or any(m>>(y^(1<<i))&1 for i in range(n)): continue
        T=sorted(S+[y])
        if canon(T) in C: inside+=1
        else:
            assert not_storable(T),T
            outside+=1
assert canon([0]) in C
# --- 4. not exactly realizable: case tree + exact Farkas certificates (ties allowed: zero field = not strictly stable)
def row(x,i,sym):
    prs=[(p,q) for p in range(n) for q in range(n) if (p<q if sym else p!=q)]
    v=[0]*(n+len(prs));v[i]=sg(x,i)
    for k,(p,q) in enumerate(prs):
        if p==i or (sym and q==i): v[n+k]=sg(x,p)*sg(x,q)
    return v
def tree(S,sym):
    A0=[row(x,i,sym) for x in S for i in range(n)];R=[x for x in range(N) if x not in S and not any((x^(1<<i)) in S for i in range(n))]
    f=[0]
    def rec(ch,R):
        A=A0+[[-t for t in row(x,i,sym)] for x,i in ch];nz=[1]*len(A0)+[0]*len(ch)
        if farkas(A,nz) is not None: f[0]+=1;return
        if not R: raise SystemExit(f'REALIZABLE? {S} sym={sym}')
        # pick the most constrained state by one-step look-ahead
        best=None
        for x in R:
            ok=[i for i in range(n) if farkas(A+[[-t for t in row(x,i,sym)]],nz+[0]) is None]
            f[0]+=n-len(ok)
            if best is None or len(ok)<len(best[1]): best=(x,ok)
            if len(ok)<=1: break
        for i in best[1]: rec(ch+[(best[0],i)],[z for z in R if z!=best[0]])
    rec([],R);return f[0]
if a==0:
    for m,st in diff: print('not realizable:',{'asym':'symmetric weights','none':'any weights'}[st],bits(m),'certificates',tree(bits(m),st=='asym'),flush=True)
# --- 5. sanity check: stable sets of random networks are all in the list with a compatible status
rnd=random.Random(20261230+a);seen=0
for t in range(400):
    sym=t%2;c=rnd.choice([0,2,4]);w=[[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i!=j: w[i][j]=2*(rnd.randint(-3,3)-c)
    if sym:
        for i in range(n):
            for j in range(i): w[i][j]=w[j][i]
    F,e=stable_set([2*rnd.randint(-4,4)+1 for _ in range(n)],w);assert e
    if F:
        st=C[canon(bits(F))];assert st=='sym' or (st=='asym' and not sym);seen+=1
print(f'n={n} part {a}/{b} classes {len(L)} {count}; extensions listed {inside}, excluded {outside}; dichotomies {len(memo)}; random networks {seen}; OK')
