"""Many blocks, including irregular blocks. See Pivot.md."""
from functools import cache
from math import comb, isqrt
from pivot import lines, stab, genuine


@cache
def part(b,N,k):
    value = 0
    for d in range(1,(b-1)//(k-1)+1):
        q = (b+d-1)//d
        T = (N+d-1)//d+1+isqrt(N)
        g = sum(count*stab(length,k) for length,count in lines(b,d))
        core = (1+(q>=2*k-1))*N
        value += min(g*N,core+g*T)
    return value


def test(n,k):
    return max((part(b,n-b,k)*n//b,b) for b in range(1,n+1))


def budget(n):
    return comb(n,2)+1 - genuine(n,3)-(n-1-(3*n+2)//10)


def cover(lo,hi,a,b,k,density=False):
    # u is the length of an arbitrary block, a <= u <= b.
    b = min(b,hi)
    if a>b:
        return 0
    cap = hi*part(b,hi-a,k)//a
    available = comb(lo,2)+1-genuine(hi,3)-(hi-1-(3*hi+2)//10)
    required = hi*hi//40 if density else hi-2
    if cap+required <= available:
        return 1
    if lo==hi and a==b:
        raise ArithmeticError((lo,a,k,cap,available))
    if hi-lo>=b-a:
        j = (lo+hi)//2
        return cover(lo,j,a,b,k,density)+cover(j+1,hi,a,b,k,density)
    j = (a+b)//2
    return cover(lo,hi,a,j,k,density)+cover(lo,hi,j+1,b,k,density)


ranges = [(45,100,22),(101,200,25),(201,300,28),(301,500,31),(501,819,34)]


if __name__ == '__main__':
    counts = [cover(lo,hi,k,hi,k) for lo,hi,k in ranges]
    print("Arbitrary partition", counts, sum(counts))
    print("Many crooked rows",cover(45,819,45,819,45,True))
