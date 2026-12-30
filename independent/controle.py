# Relecture : poids, orbites, exclusions exactes, contre-exemple n=7. Arithmetique entiere/fractions seulement, sans numpy/scipy.
# Written in French by a reviewing agent. usage: python3 independent/controle.py <directory of classes.txt>
import sys, itertools, json
from fractions import Fraction as Q
from functools import lru_cache
D=sys.argv[1]
def s(x,i): return 2*((x>>i)&1)-1
def lire(f):
    R=[]
    for l in open(f):
        if l.startswith('#') or not l.strip(): continue
        g,d=l.split('|'); n,m,st,h=g.split(); n=int(n); h=[int(v) for v in h.split(',')]; assert len(h)==n
        E=[]
        for t in d.split(): i,j,w=map(int,t.split(':')); assert 0<=i<n and 0<=j<n and i!=j; E.append((i,j,w))
        assert len({(i,j) for i,j,_ in E})==len(E); R.append((n,int(m),st,h,E))
    return R
def matrice(n,E,sym):
    w=[[0]*n for _ in range(n)]
    for i,j,q in E:
        if sym: assert i<j; w[i][j]=w[j][i]=q
        else: w[i][j]=q
    return w
def etat(n,h,w):
    st=[];larges=0
    for x in range(1<<n):
        c=[s(x,i)*(h[i]+sum(w[i][j]*s(x,j) for j in range(n))) for i in range(n)]
        if all(v>0 for v in c): st.append(x)
        elif all(v>=0 for v in c): larges+=1
    return st,larges
# simplexe exact (Bland) : v>=0, somme v_k ligne_k = 0, somme des v des lignes strictes = 1
def motzkin(A,B):
    """A w>0, B w>=0. Rend ('non',v) certificat, ou ('oui',w) solution ; les deux sont reverifies exactement."""
    L=A+B; m=len(L[0])+1; K=len(L)
    T=[[Q(L[k][c]) for k in range(K)]+[Q(int(c==r)) for r in range(m)]+[Q(0)] for c in range(m-1)]
    for c in range(m-1): T[c]=[Q(L[k][c]) for k in range(K)]+[Q(int(c==r)) for r in range(m)]+[Q(0)]
    T.append([Q(int(k<len(A))) for k in range(K)]+[Q(int(r==m-1)) for r in range(m)]+[Q(1)])
    base=[K+r for r in range(m)]
    z=[-sum(T[r][k] for r in range(m)) for k in range(K)]+[Q(0)]*m+[-sum(T[r][-1] for r in range(m))]
    while True:
        e=next((k for k in range(K) if z[k]<0),None)
        if e is None: break
        best=None
        for r in range(m):
            if T[r][e]>0:
                q=(T[r][-1]/T[r][e],base[r])
                if best is None or q<best[0]: best=(q,r)
        r=best[1]; p=T[r][e]; T[r]=[a/p for a in T[r]]; P=T[r]
        for t in range(m):
            if t!=r and T[t][e]: q=T[t][e]; T[t]=[a-q*b if b else a for a,b in zip(T[t],P)]
        q=z[e]; z=[a-q*b if b else a for a,b in zip(z,P)]; base[r]=e
    if z[-1]==0:
        v=[Q(0)]*K
        for r in range(m):
            if base[r]<K: v[base[r]]=T[r][-1]
        assert all(a>=0 for a in v) and all(sum(v[k]*L[k][c] for k in range(K) if v[k])==0 for c in range(m-1)) and sum(v[:len(A)])==1
        return 'non',v
    y=[1-z[K+r] for r in range(m)]; w=[-y[c] for c in range(m-1)]   # duales
    if not all(sum(a*b for a,b in zip(l,w))>0 for l in A): w=[-a for a in w]
    assert all(sum(a*b for a,b in zip(l,w))>0 for l in A) and all(sum(a*b for a,b in zip(l,w))>=0 for l in B)
    return 'oui',w
def reste(n,S): return [x for x in range(1<<n) if x not in S and all(x^(1<<i) not in S for i in range(n))]
def tous_exclus_asym(n,S):
    """neurones independants : LP separe par neurone (n inconnues), recherche exhaustive des affectations x->i"""
    R=reste(n,S); SS=set(S); nb=[0,0]
    lg=lambda x,i:[s(x,i)*(1 if j==i else s(x,j)) for j in range(n)]
    @lru_cache(None)
    def poss(i,X): nb[0]+=1; return motzkin([lg(x,i) for x in S],[[-a for a in lg(x,i)] for x in sorted(X)])[0]=='oui'
    for i in range(n): assert poss(i,frozenset())          # stockable
    def rec(af,R):
        nb[1]+=1
        if not R: return True
        b=None
        for x in R:
            o=[i for i in range(n) if poss(i,af[i]|{x})]
            if b is None or len(o)<len(b[1]): b=(x,o)
            if not o: return False
        x,o=b
        return any(rec([a|{x} if k==i else a for k,a in enumerate(af)],[y for y in R if y!=x]) for i in o)
    return not rec([frozenset()]*n,R),nb
def lgs(n,x,i):
    v=[0]*n; v[i]=s(x,i)
    return v+[s(x,p)*s(x,q) if i in(p,q) else 0 for p in range(n) for q in range(p+1,n)]
def exclu_sym(n,S):
    R=reste(n,S); A=[lgs(n,x,i) for x in S for i in range(n)]; nb=[0,0]
    r,w=motzkin(A,[]); assert r=='oui'   # stockable en symetrique
    def ok(B): nb[0]+=1; return motzkin(A,B)[0]=='oui'
    def rec(B,R):
        nb[1]+=1
        if not R: return True
        b=None
        for x in R:
            o=[i for i in range(n) if ok(B+[[-a for a in lgs(n,x,i)]])]
            if b is None or len(o)<len(b[1]): b=(x,o)
            if len(o)<=1: break
        x,o=b
        return any(rec(B+[[-a for a in lgs(n,x,i)]],[y for y in R if y!=x]) for i in o)
    return not rec([],R),nb
if __name__=='__main__':
    L=lire(D+'/classes.txt'); cp={}; exc=[]; 
    with open('listes.txt','w') as f:
        for n,m,st,h,E in L:
            F,la=etat(n,h,matrice(n,E,st!='asym')); S=[x for x in range(1<<n) if m>>x&1]
            if st=='none': assert set(S)<=set(F); 
            else: assert S==F and la==0      # la : etats non stricts tels que tous les s_i f_i>=0 (avec egalite)
            cp[n,st]=cp.get((n,st),0)+1; f.write(f'{n} {m}\n')
            if st!='sym': exc.append((n,m,st,S))
    print('poids controles',cp,flush=True)
    A=lire(D+'/storable_not_exact.txt')
    for n,m,st,h,E in A:
        F,_=etat(n,h,matrice(n,E,True)); S=[x for x in range(1<<n) if m>>x&1]; assert set(S)<=set(F); print('stockable sym',S,'stables en plus',sorted(set(F)-set(S)))
    assert {m for _,m,*_ in A}=={m for n,m,st,S in exc if st=='asym'}
    for n,m,st,S in exc:
        if st=='none': r,nb=tous_exclus_asym(n,S); print('n',n,S,'exclue en asym (conv. large) :',r,'LP exacts',nb[0],'noeuds',nb[1],flush=True); assert r
        else: r,nb=exclu_sym(n,S); print('n',n,S,'exclue en sym (conv. large) :',r,'LP exacts',nb[0],'noeuds',nb[1],flush=True); assert r
    d=json.load(open(D+'/example7.json')); S=d['S']; F,la=etat(7,d['h'],d['w']); assert all(d['w'][i][i]==0 for i in range(7))
    print('n=7 stables',F,'exact',F==sorted(S),'etats a egalite',la, 'en strict : champs nuls non stables',la)
    r,v=motzkin([lgs(7,x,i) for x in S for i in range(7)],[]); print('n=7 sym :',r,'support',[(S[k//7],k%7,str(a)) for k,a in enumerate(v) if a])
    for i,X in((0,(20,23,41,106)),(6,(2,36,70,97))): print('neurone',i,'somme h',sum(s(x,i) for x in X),'coef',[sum(s(x,i)*s(x,j) for x in X) if j!=i else '-' for j in range(7)])
    # toutes les parties a 7 elements de S7 sont-elles stockables en symetrique ?
    print('S7 minimal pour l inclusion :',all(motzkin([lgs(7,x,i) for x in S if x!=y for i in range(7)],[])[0]=='oui' for y in S))
