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
