"""Exact arithmetic audit of the proposed nonstarred n>=820 cutoff.
Uses O'Keefe v1 Lemmas 4.3--5.1, Proposition 7.1, (10.1),(10.4)--(10.5),
Proposition 10.1, Section 22.5, and earlier concentrated/two-point reductions.
This verifies scalar inequalities only, not the imported mathematical proof.
Run Python 3.10+; standard library only.
"""
from math import comb,isqrt,ceil
from functools import lru_cache
def S(n,k):
 if n<k:return 0
 a=(n+1)//2;b=n//2+1
 def t(v):return (v+1)*(v+2)//2 if v>=0 else 0
 return a*b-t(k-2)+t(k-2-a)+t(k-2-b)-t(k-2-a-b)
def V(n,i,t):return t*(n-i-2)-comb(t,2)
@lru_cache(None)
def stock(n,r):
 return sum(S(1+(n-1)//d,r) for d in range(1,(n-1)//(r-1)+1))
@lru_cache(None)
def G(n,r):
 return stock(n,r)+max(sum(comb(r-t,2)-(t==1) for t in range(1,r-1) if g%t==0) for g in range(1,n))
# Lower intrinsic-triple price: Proposition 7.1 only, including the uniform a>=31 row.
table=[(2,4,4,4,4),(4,7,10,10,10),(6,11,14,20,20),(11,14,21,26,35),(14,24,31,32,44),(19,30,44,48,52),(22,44,50,64,64),(31,46,72,108,108),(34,70,78,108,120),(45,72,114,114,157),(50,96,120,154,177),(57,106,160,172,219),(64,128,170,228,230),(79,132,212,238,292),(84,174,216,302,316),(101,174,278,306,399),(108,212,282,392,408),(119,224,348,398,515),(128,258,358,490,524),(149,262,420,500,555),(156,316,426,594,620),(175,322,510,598,737),(186,366,514,716,737),(203,382,596,714,737),(214,432,606,749,749),(241,434,700,810,810),(248,510,698,755,755)]
def cost(m,j):
 return min([v[j-1] for i,v in enumerate(table,4) if i>=m]+[(175,322,510,598,737)[j-1]])
# Section 22.5: first-kind cliques only, i=1; long-interval union plus cut estimates.
@lru_cache(None)
def L(n,m,u,p):
 if m<2*u+2:return 10**9
 k=m-u; pmax=S(n,m); total=0
 for d in range(1,(n-1)//(k-1)+1):
  t=2+max([u//(q-1) for q in range(2,u+2) if d%q==0]+[0]);T=(n+d-1)//d;b=min(d,n-(k-1)*d);c=(T-t+1)//(k-t+1);f=min(c,2+(t-2)//(k-t+1))
  X=n;v=T
  l=max(m,t*d,n-(k-t)*d);pl=p-pmax+S(n,l)
  if pl>0:
   lo,hi=l,n
   while lo<hi:
    mid=(lo+hi)//2
    if S(mid,l)>=pl:hi=mid
    else:lo=mid+1
   E=n-lo;X=E;v=min(T,1+(E+d-1)//d) if E else 0
  # Section 22.5 cut bound for first-kind cliques, i=1.
  l=max(m,t*d);pl=p-pmax+S(n,l);w=(t-1)*d;rp=(k-t)*d+1
  def cut(N,P,w):
   if 2*w>=N+1 or P<=w*(N+1-w):return N
   return N-2*w-isqrt(4*(P-w*(N+1-w))-1)
  if k>=2*t-1 and pl>0:
   z0=cut(n,pl,w)
   if pl<=S(n-rp,l):
    bp=(n+1-rp+isqrt((n+1-rp)**2-4*pl))//2
    Q=pl-w*(bp+cut(n-rp,pl,w))
    j=0 if Q<=0 else max(0,(isqrt(8*Q+1)-3)//2)
    while Q>0 and comb(j+2,2)<Q:j+=1
    z0=max(z0,n-j)
   X=min(X,z0)
  pi=c;gam=min(b*pi,(n-(t-1)*d)//(k-t+1))
  def F(a,l,r):
   if not a*l:return 0
   g=min(gam,l*pi);w=f*a
   D=2*min((u-r)*w,(u-r)*a+(t-1)*g)+u*(g-1)
   return min(l*c*a,c*a+D,max(w,(2*w-1+D+isqrt((2*w-1+D)**2-4*w*(w-1)))//2))
  h=min(T,v)+u;V=min(v,2*T-t);z=min(X,h);Z=min(X,V);B=max(z,Z)
  def U(l):return min(c*l*X,f*X+F(B,l,0))
  A=max(F(z,b,0),U(1)+F(min(z,Z),b-1,1),F(Z,b,0) if Z>z else 0)
  total+=min(U(b),A)
 return total
def T(n,p):
 # 10.1 bound uP-Y <= (u+1)^3/12 + un + n^2/4 + n/6
 u=max(0,isqrt(4*p)-1)
 return min(comb(n,3)-(n-1)**2//4,(12*(comb(n,3)-(n-1)**2//4)+(u+1)**3+12*u*n+3*n*n+2*n-12*u*p)//12)
@lru_cache(None)
def E(n,q,t):
 N=n-1
 if q==1:return 0
 # Sum the t largest gap corrections (Lemma 5.1).
 return sum(sorted([H(g,q) for g in range(1,N+1)]+[H(g,q) for g in range(1,N//2+1)],reverse=True)[:t])
@lru_cache(None)
def H(g,q):
 def ps(g):return [p for p in range(2,g+1) if g%p==0 and all(p%d for d in range(2,isqrt(p)+1))]
 if g==1:return 0
 P=ps(g);pi=P[0];z=0
 for b in range(2,g+1):
  if g%b:continue
  pp=[p for p in P if b%p==0];phi=b
  for p in pp:phi=phi//p*(p-1)
  z+=max(0,q*(sum(p<pp[0] for p in P)+2*sum(p!=pi for p in pp))-phi)
 return z
@lru_cache(None)
def W(n,m,r,s,q):
 return V(n,0,s)+E(n,q,s)+sum(V(n,i,r-1)+E(n,q,r-1) for i in range(1,m))
def bound(n,m,r,s,p):
 pp=max(0,p-comb(r-1,2));w=W(n,m,r,s,1)
 C=w
 B=T(n,p)
 for j in range(1,6):
  a=cost(r,j)
  ww=W(n,m,r,s,j)+(j-1)*n
  bb=B
  for i in range(1,j):
   ll=min(w,L(n,r,i,pp));ww+=ll;bb+=(cost(r,i+1)-cost(r,i))*ll
  C=min(C,ww//j,n+bb//a)
 return C
def bound2(n,m,r,s,p):
 C=bound(n,m,r,s,p);B=T(n,p)
 # root X <= V0(s), omitters all size >=s
 # ordinary of size >=s lower bound from stock of short rows
 pp=max(0,p-S(n,4)+S(n,s)) 
 X=V(n,0,s)
 for j in range(1,6):
  a=cost(s,j);bb=B
  ww=W(n,m,r,s,j)+(j-1)*X
  for i in range(1,j):
   ll=min(C,L(n,s,i,pp));ww+=ll;bb+=(cost(s,i+1)-cost(s,i))*ll
  C=min(C,ww//j,X+bb//a)
 return C
def test2(n,m,r,s,lo=None):
 global intervals

 D=comb(n if lo is None else lo,2);gp=G(n,r)-S(n,r);maxp=min(S(n,4),S(n,r)+comb(r-1,2));w=W(n,m,r,s,1)
 p=max(0,D-gp-w)
 while p<=maxp:
  C=bound2(n,m,r,s,p)
  hi=min(maxp,D-1-gp-C)
  if hi<p:return (p,p+gp+C-D)
  intervals+=1
  p=hi+1
 return None


def group(lohi):
 global intervals
 intervals=0
 lo,n=lohi
 s0=isqrt((729*n-1)//400)
 cases=0
 for r in range(4,s0+1):
  for s in range(r,s0+1):
   cases+=1
   ans=test2(n,r,r,s,lo)
   assert ans is None,(lo,n,r,s,ans)
 return lo,n,cases,intervals

def prelim():
 from fractions import Fraction as F
 from math import factorial
 # 10.2 large-omitter margins on normalized H count, for all n>=820.
 assert sum((F(23,4)-F(1,3))**j/factorial(j) for j in range(26))>F(1999,9)
 for z in [F(27,20),F(8,5)]:
  assert F(5,12)/z**2+z**4/75+z/26-z*z/1352+F(129,800)+F(8,676)<F(497,1000)
 assert F(1448485973897,2985900044400)+F(8,820)<F(497,1000)
 assert F(129,800)+F(1,4)+F(1,16)-F(1,512)+F(8,820)<F(497,1000)
 assert F(497,1000)<F(1,2)-F(3,2*820)
 # For n<=999 exclude >=2 triples before applying grouped H check.
 worst=(-10**9,)
 for n in range(820,1000):
  s=isqrt((729*n-1)//400);D=comb(n,2)+1
  r0=next((r for r in range(3,s+1) if G(n,r)+V(n,0,s)+sum(V(n,i,r-1) for i in range(1,r))>D),s+1)
  assert r0>=4
  for r in range(r0,s+1):
   B=G(n,r)+V(n,0,s)+V(n,1,r)+n-4
   assert B<=D,(n,r,B-D)
   worst=max(worst,(B-D,n,r))
 print('PASS finite triple exclusion: max excess',worst,flush=True)
 # For n>=1000 use Proposition 10.1, and only consider more than N-floor(N/4) triples.
 worst=(-10**9,)
 for n in range(1000,1180):
  N=n-1;s=isqrt((729*n-1)//400);D=comb(n,2)+1
  tmin=N-N//4+1
  B=stock(n,3)+max(9*(n-2),V(n,0,s)+4*(n-3),V(n,0,s)+V(n,1,s)+max(1,n-2-tmin))
  assert B<=D,(n,B-D)
  worst=max(worst,(B-D,n))
 print('PASS 1000--1179 short-triple tail: max excess',worst,flush=True)
 # From 1180 onward all three crooked counts <= 2.7*n**1.5 + n.
 # Stock (14.3) normalized <=329/800+(1+log(n/2))/n.
 assert sum(F(32,5)**j/factorial(j) for j in range(26))>590
 assert F(687,20)**2<1180
 assert F(329,800)+F(27,10)/F(687,20)+F(2,1180)+F(32,5*1180)<F(1179,2360)
 print('PASS analytic large-order inequalities',flush=True)

if __name__=='__main__':
 import argparse
 from concurrent.futures import ProcessPoolExecutor
 ap=argparse.ArgumentParser()
 ap.add_argument('--jobs',type=int,default=4)
 args=ap.parse_args()
 prelim()
 groups=[(lo,min(999,lo+4)) for lo in range(820,1000,5)]
 cases=boxes=0
 with ProcessPoolExecutor(max_workers=args.jobs) as ex:
  for lo,n,a,b in ex.map(group,groups):
   cases+=a;boxes+=b
   print('PASS group',lo,n,'threshold pairs',a,'ordinary-count intervals',b,flush=True)
 print('PASS ALL',len(groups),'groups;',cases,'threshold pairs;',boxes,'ordinary-count intervals',flush=True)
