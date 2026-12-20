from general import *
from prices import price
if not __debug__: raise RuntimeError("Enable assertions")
def expok(z,B):return sum(z**i/factorial(i) for i in range(25))>B
assert expok(F(6),F(820,3)) and expok(F(8),2000)
def dense(n):
 N=n-1
 return stock(n,3)+V(n,0,17*N//200)+3*N-comb(n,2)-1
bad=[(n,dense(n)) for n in range(820,2000) if dense(n)>0]
print('Exceptions:',bad)
assert bad==[(841,44)] and dense(841)-V(841,0,71)+V(841,0,70)<0
def loss(c):
 v=0
 for d in range(13,421):
  L=840//d+1
  a=(c-1)//d;b=(841-c)//d
  v+=S(L,3)-((a+1)*(b+1)-1-int(a>0)-int(b>0))
 return v
assert min(map(loss,range(1,842)))==609
# stock <= 329/800 n^2 + n(1+log n) by summing (n/d+2)^2/4
# d<=N/2; log 2000 < 8. V0(s)<=.085n^2-.085^2 n^2/2
assert F(329,800)+F(12,2000)+F(17,200)-F(17,200)**2/2 < F(1,2)-F(1,4000)
for n in range(820,1000):
 s=isqrt((729*n-1)//400);D=comb(n,2)+1
 for r in range(2,s+1):
  assert G(n,r)+n-1+V(n,0,s)+V(n,1,r)+n-4<=D,(n,r)
  if r<=3:assert G(n,r)+V(n,0,s)+sum(V(n,i,r-1) for i in range(1,r))<=D
print('small-order elementary branches pass')
for n in range(1000,2000):
 s=isqrt((729*n-1)//400)
 assert stock(n,3)+max(4*n,V(n,0,s)+V(n,1,s)+n)+n-1<=comb(n,2)+1,n
assert F(329,800)+F(11,2000)+F(27,10*44)<F(1,2)-F(1,4000)
print('small omitter with many short rows pass')
for z in [F(27,20),F(8,5)]:
 assert F(5,12)/z**2+z**4/75+z/28+F(129,800)+F(11,1352)+F(11,4*820)<F(1,2)
assert F(129,800)+F(1,4)+F(1,16)+F(11,1352)+F(19,4*820)<F(1,2)
# m/N^2 >= (0.3-0.4/N)(0.3-1.4/N)/2
e=F(1,819)
assert F(234,100)*e+e*e < (F(7,100)-4*e)*(F(3,10)-F(2,5)*e)*(F(3,10)-F(7,5)*e)/2
print('outer analytic comparisons pass')
for z,t,K in table:
 lam=1-F(t,100);H=1-F(z,100)*(1-lam*F(64,100))
 assert (H+F(2,1600))**2/4+lam*(F(3,1600)+F(4,1600**2))<=lam*F(3,10)
assert sum(F(1,p*p) for p in range(2,1001) if all(p%i for i in range(2,isqrt(p)+1)))+F(1,1998)<F(453,1000)
assert sum(F(1,i*i) for i in range(2,101))+F(1,100)<F(129,200)
for a in range(30,256):
 for k in range(2,a): assert 50*price(a,k)>=9*min(5,a-k)*a*a
print('pitch and large-price checks pass')
from math import prod
from prices import primes,U
ps=primes[:6]
assert prod(1-F(1,p*p) for p in ps)-F(453,1000)+sum(F(1,p*p) for p in ps)>F(3,5)
assert 2*sum(F(1,d) for d in range(2,30031) if 30030%d==0 and sum(d%p==0 for p in ps)%2==0)<=F(3,2)
assert sum(F(1,d) for d in range(2,31) if 30%d==0)==F(7,5)
assert prod(1-F(1,p*p) for p in ps[:3])==F(16,25)
E=[6,8,9,10,15,25]+[p for p in primes if p>=7]
for k in range(2,256):
 assert 9*U[k]>=2*k*k
 if k>=16:assert 4*U[k]>=k*k
 if k>=32:assert 5*(comb(k,2)-sum(comb((k+d-1)//d,2) for d in E))>=2*(k+1)**2
for ds,cap in [(primes,46),(E,14)]:
 assert sum(F(1,d*d) for d in ds if d<=43)+F(1,86)<F(cap,100)
assert expok(F(6),256) and expok(F(10),14400) and expok(F(31,6),F(1353,9))
assert F(27,100)-F(7,512)>F(1,4) and F(43,100)-F(7,512)>F(2,5)*F(257,256)**2
assert F(10,9)*(1-F(36,256))>F(95,100) and F(2,9)*F(251,256)**2>F(19,100)
print('sieve and rounding constants pass')
