"""n = 7: eight states that are exactly the stable states of a network with general weights,
but cannot all be stable with symmetric weights. Exact integer check, standard library only."""
if not __debug__: raise SystemExit("do not run with -O")
from fractions import Fraction as Q
import json
d=json.load(open('example7.json'));n=7;S=d['S'];sg=lambda x,i:1 if x>>i&1 else -1
h,w=d['h'],d['w']
assert all(w[i][i]==0 for i in range(n))
F=[x for x in range(1<<n) if all(sg(x,i)*(h[i]+sum(w[i][j]*sg(x,j) for j in range(n)))>0 for i in range(n))]
assert set(S)==set(F) and all(h[i]+sum(w[i][j]*sg(x,j) for j in range(n))!=0 for x in range(1<<n) for i in range(n));print('stable states of the asymmetric network:',len(F),', exactly S =',S)
c={(x,i):q for x,i,q in d['certificate']};assert all(q>0 and x in S for (x,i),q in c.items())
for i in range(n): assert sum(q*sg(x,i) for (x,k),q in c.items() if k==i)==0
for i in range(n):
    for j in range(i): assert sum(q*sg(x,i)*sg(x,j) for (x,k),q in c.items() if k in(i,j))==0
print('certificate with',len(c),'multipliers, all equal to',sorted(set(c.values())),': a positive sum equals 0, so symmetric weights are impossible; OK')
