from general import F,isqrt
from prices import primes
from math import prod
if not __debug__:raise RuntimeError
B=14400
# List compressed divisors by their next distinct prime, allowing all powers.
def visit(t,start=0,first=None,eta=0,phi=1):
 ans=0 if first is None else max(0,5*(first+2*eta)-phi)
 for i in range(start,t):
  p=primes[i]; v=phi*(p-1)
  while v<10*t:
   ans+=visit(t,i+1,i if first is None else first,eta+(i!=0),v)
   v*=p
 return ans
for t in range(1,11): assert 576*visit(t)<=7*max(B,1+prod(primes[:t]))
assert 576*2*110**3<=7*prod(primes[:11])
peak=F(0)
for b in range(162):
 w=F(27,2400)+F((b+1)**2,B)
 if b>=30:
  h=b-5
  L=F(1,h)+F(1,2*h-4)+20*(11+F(5,h))/B+F(4,h*(h-4))
 for j in range(257):
  hi=min(F(j+1,1024),F((B+1)**2,4*B*B))
  C=w
  if b>=30:
   a=F(isqrt(4096*j),1024)
   T=F(1,6)+min(0,a**3/12+F(2,B)-a*j/1024)
   R=T*F(50*B,9*b*b)
   C=min(C,F(1,B)+min(R,(4*L+min(F(583,576)*w,R))/5))
  peak=max(peak,C+hi+F(129,800)+F(11,B))
print('41634 rectangles, maximum',peak)
assert peak<F(1,2)-F(5,4*B)
