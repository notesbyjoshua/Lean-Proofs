from math import comb,isqrt,factorial
from fractions import Fraction as F
def S(L,k):
 if L<k:return 0
 a=(L+1)//2;b=L//2+1
 def t(v):return (v+1)*(v+2)//2 if v>=0 else 0
 return a*b-t(k-2)+t(k-2-a)+t(k-2-b)-t(k-2-a-b)
def V(n,i,t):return t*(n-i-2)-comb(t,2)
# n>=676 and previous s bound. We refine after excluding >=2 triples.
# log((2n+1)/9) + 1/3 < 23/4 for n<=999
assert sum((F(23,4)-F(1,3))**j/factorial(j) for j in range(26))>F(1999,9)
min_products={}; oldest={}; rmins={}; sm={}; triple_worst=(-10**9,)
for n in range(676,1000):
 N=n-1;s0=isqrt((729*n-1)//400);D=comb(n,2)+1
 G3=sum(S(1+N//d,3) for d in range(1,N//2+1))
 divs=[[] for _ in range(n)]
 for t in range(1,s0):
  for g in range(t,n,t):divs[g].append(t)
 G={}
 for r in range(3,s0+1):
  H=max(sum(comb(r-t,2)-(t==1) for t in divs[g] if t<=r-2) for g in range(1,n))
  G[r]=min(G3,sum(S(1+N//d,r) for d in range(1,N//(r-1)+1))+H)
 def rmin(s):
  return next((r for r in range(3,s+1) if G[r]+V(n,0,s)+sum(V(n,i,r-1) for i in range(1,r))>D),s+1)
 r0=rmin(s0)
 assert r0>=7,(n,r0)
 # Two triples force a common pair. C missing pair <= n-4. 
 for r in range(r0,s0+1):
  B=G[r]+V(n,0,s0)+V(n,1,r)+n-4
  assert B<=D,(n,r,B-D)
  triple_worst=max(triple_worst,(B-D,n,r))
 # Now H=F minus at most one triple, size >= D. If s>=36,
 # section 10.2 (t=2s^2/5<=n) gives H/n^2 <= U(s).
 # Since s<=s0<1.35sqrt(n), indeed t<n.
 def u(s):
  return F(129,800)+F(s,n)-F(s*s,2*n*n)+F(5*n,12*s*s)+F(s**4,75*n*n)+F(7,n)
 s=max([min(35,s0)]+[s for s in range(36,s0+1) if u(s)>=F(n-1,2*n)])
 sm[n]=s
 rm=rmin(s);rmins[n]=rm
 best=10**9
 for r in range(rm,s+1):
  base=G[r]+V(n,0,s)+V(n,1,r)
  best=min(best,(D-base)//(n-4))
 min_products[n]=best
for k in range(4,9):
 bad=[n for n in min_products if min_products[n]<(k-2)**2 or rmins[n]<=k]
 print('H_',k,'>=3 for all n from',max([675]+bad)+1,'to 999')
print('r minimum',min(rmins.values()), '820-999',min(rmins[n] for n in range(820,1000)))
print('two-triples exclusion maximum upper-bound excess',triple_worst)
for n in (676,700,750,800,820,850,900,950,999):
 print(n,'s<=',sm[n],'r>=',rmins[n],'product<=',min_products[n])
# Eq. (14.8), two-point transversal, both exclusive minima >=9.
worst9=(-10**9,)
for n in range(300,2500):
 N=n-1; Z=comb(n-2,2)
 G=sum(S(1+N//d,9) for d in range(1,N//8+1))
 U=N+84+G+(2*Z+5*N+7*n-2*S(n,9))//6
 assert U<=comb(n,2)+1,(n,U)
 worst9=max(worst9,(U-(comb(n,2)+1),n))
assert F(1,2)-F(329,800)-F(1,12)>F(5+8,2500)+F(84,2500**2)
print('14.8 max excess:',worst9)
