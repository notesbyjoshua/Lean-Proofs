"""Finite parts of the two sieve estimates on p. 39 of O'Keefe v1."""
from fractions import Fraction as F
from math import comb

def primes(bound):
    return [p for p in range(2,bound+1) if all(p%d for d in range(2,p))]

def lower(k,divisors):
    return comb(k,2)-sum(comb((k+d-1)//d,2) for d in divisors if d<k)

def check():
    ps=primes(255)
    E=[6,8,9,10,15,25]+[p for p in ps if p>=7]
    for ds,k0,target,cap in [(ps,16,lambda k:F(k*k,4),F(46,100)),
                              (E,32,lambda k:F(2*(k+1)**2,5),F(14,100))]:
        for k in range(k0,256):
            if lower(k,ds)<target(k): raise ArithmeticError(k)
        # The remaining primes are odd. Integrate x^-2 over successive pairs.
        if sum(F(1,d*d) for d in ds if d<=43)+F(1,86)>=cap:
            raise ArithmeticError("tail")
        if F(256**2,2)*(1-cap)-F(7*256,2)<target(256):
            raise ArithmeticError("transition")
    print("both sieve ranges and reciprocal-square tails passed")
if __name__=='__main__':check()
