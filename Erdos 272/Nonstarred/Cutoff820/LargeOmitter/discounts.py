from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
from math import prod
def allowed(z,t):
    lam=1-t
    for h,c,f,E in [(288,F(607,1000),F(61,100),1),(1600,F(3,5),F(16,25),3)]:
        H=1-z*(1-lam*f)
        if (H+F(2,h))**2/4+lam*(F(E,h)+F(4,h*h))>lam*c/2:return False
    return True
def catalogue():
    # Independent rational check of the large-h sieve constants of (11.8).
    primes=[p for p in range(2,1001) if all(p%d for d in range(2,p))]
    first=primes[:6]
    def require(ok):
        if not ok: raise ArithmeticError("sieve constants")
    tail=sum(F(1,p*p) for p in primes[6:])+F(1,2*999)
    require(prod(1-F(1,p*p) for p in first)-tail>=F(3,5))
    plus=(prod(1+F(1,p) for p in first)+prod(1-F(1,p) for p in first))/2-1
    require(2*plus<=F(3,2))
    require(prod(1-F(1,p*p) for p in first[:3])<=F(16,25))
    require(prod(1+F(1,p) for p in first[:3])-1<=F(7,5))
    sums={}
    data=(Path(__file__).resolve().parents[3]/'.lake/gap-audit/increments.txt').read_bytes()
    if sha256(data).hexdigest()!='b726851406615be9b39b7a811ef0a96cde466fa4a29921b6384a3e138c28c32c':
        raise ValueError('unexpected pitch increments')
    for line in data.splitlines():
        i,j,h,d=map(int,line.split())
        key=(F(i,100),F(j,100))
        sums[key]=sums.get(key,F(0))+F(d,100*h)
    for i in range(51):
        z=F(i,100)
        t=max(F(j,100) for j in range(51) if allowed(z,F(j,100)))
        yield z,t,F(-(-1000*sums.get((z,t),0)//1),1000)
if __name__=='__main__':
    for z,t,k in catalogue():print(int(100*z),int(100*t),int(1000*k))
