import itertools,os,sys
from collections import Counter,defaultdict
P=os.environ.get('CLASSES','classes.txt')
def load(n):
    L=[]
    for l in open(P):
        if l[0]=='#' or int(l.split()[0])!=n: continue
        g,d=l.split('|');_,m,st,h=g.split();m=int(m);w=[[0]*n for _ in range(n)]
        for t in d.split():
            i,j,q=map(int,t.split(':'));w[i][j]=q
            if st!='asym': w[j][i]=q
        L.append(([x for x in range(1<<n) if m>>x&1],st,list(map(int,h.split(','))),w))
    return L
def cert(n,S): # 2-sommes
    for i in range(n):
        A=[x for x in S if x>>i&1];B=[x for x in S if not x>>i&1]
        for a in A:
            if a^(1<<i) in B: return i,[a],[a^(1<<i)]
        D={}
        for a,b in itertools.combinations(A,2): D[tuple((a>>j&1)+(b>>j&1) for j in range(n) if j!=i)]=[a,b]
        for a,b in itertools.combinations(B,2):
            k=tuple((a>>j&1)+(b>>j&1) for j in range(n) if j!=i)
            if k in D: return i,D[k],[a,b]
def act(n,p,f,x): return sum((((x>>p[i])&1)^(f>>i&1))<<i for i in range(n))
def inv(S):
    return tuple(sorted(tuple(sorted(bin(x^y).count('1') for y in S)) for x in S))
if __name__=='__main__':
  for n in 2,3,4,5,6:
    L=load(n);c=Counter(inv(r[0]) for r in L);print(n,len(L),'invariants',len(c))
    if n<6:
        ps=list(itertools.permutations(range(n)));idx={}
        for k,r in enumerate(L):
            for p in ps:
                for f in range(1<<n): idx.setdefault(frozenset(act(n,p,f,x) for x in r[0]),(k,p,f))
        bad=0;rows=0
        for S,*_ in L:
            for y in range(1<<n):
                if y in S: continue
                T=S+[y];rows+=1
                if frozenset(T) not in idx and cert(n,T) is None: bad+=1
        print(' rows',rows,'sans certificat court',bad,'etiquetes',len(idx))
