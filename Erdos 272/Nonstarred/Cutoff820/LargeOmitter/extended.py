from fractions import Fraction as F
N=819
n=N+1
goal=N*n//2+1
def sq(x):return max(F(0),x)**2
def area(i,j,t):return (sq(i+j-t)-sq(i-t)-sq(j-t))/2
def phi(z,s):return sq(z-s)/2-sq(z-2*s)/4
# All intervals on a common pitch line through a pivot, length at least three.
stock_cap=sum((N//d+2)**2//4-3 for d in range(2,N//2+1))
def small(a):
    from math import gcd
    k=a-1
    t=min(n,(a-2)**2//2)
    costs=[sum(gcd(x,y)<g for x in range(g,g+k) for y in range(g,x))
           for g in range(2,k)]
    loss=6*(N//a)*sum(max(0,t-min(costs[max(0,j-2):])) for j in range(1,k))
    D3=n*(n-1)*(n-2)//6-N*N//4
    ordinary=F((t+1)**3,12)+t*n+F(n*n,4)+F(n,6)
    return N+stock_cap+a*N-F(a*a,2)+11010+F(D3+ordinary+loss,t)
def short(a,b,l,r):
    s=F(a-1,n)
    h=F(b-1,n)
    v=min(F(1,4),h-h*h/2+F(11010,n*n))
    x=F(r,n)
    y=1-2*x
    g=F(129,200)*x*(1-x)+sum(phi(y/d,s) for d in range(2,1+n//(a-1)))
    A=1-F(l,n)-s-2*(F(1,4)-v)
    D=F(1,2)+2*v
    w=max(F(0),min(A/D,(A+s)/(D+1)))
    K=F(1,4)+A*w-D*w*w/2-sq(w-s)/2
    j=min(v+x*(1-x)+phi(y,s),K)
    alpha=F(5*n,2*a*a)
    return (min(F(stock_cap,n*n),g+F(11,1352))+j+alpha*(F(1,4)+v-j)+F(2,n)+F(5,4*n))*n*n+N
from pathlib import Path
from hashlib import sha256
data=(Path(__file__).resolve().parents[3]/'.lake/gap-audit/prices.txt').read_bytes()
if sha256(data).hexdigest()!='a5341a5ab208f5219633dde5b499887df77b9d78b07a9dd1dd7dc4c94f1a7faf':
    raise ValueError("unexpected endpoint price table")
prices={(z,t):k for z,t,k in (map(int,line.split()) for line in data.splitlines())}
def many(a,b,l,r,i,j,odd,few=False):
    B=N-l
    def stock(d):
        M=F(B,d)+1
        w=min(F(j,d),max(F(i,d),M/2))
        return area(w,M-w,a-F(1,2))+F(1,8)
    X=F(min(r,max(l,F(N-i,2))))
    X=X*(N-i-X)
    G=F(129,200)*X+N*8
    Z=0
    for d in range(2,N//(a-1)+1):
        H=F(N,2*d)+1
        S=area(H,H,a-F(1,2))+F(1,8) if d!=2 or odd else 0
        A=stock(d)
        G+=max(A,S-X/(d*d))
        Z+=max(A,S)
    price=F(n,4)+F(5*n**3,12*a*a)
    if few and a<39: raise ValueError("price outside range")
    Y=3391 if a<39 else N+price if few else min(3391,N+price)
    first=11010+G+stock(1)+X+N+1+b*N-F(b*b,2)+Y
    w=min(F(j),max(F(i),F(B,2)))
    Q=area(w,B-w,F(a))
    E=F((N-b)**2-N,2)-min(Q,F(sq(N-b-l),4))
    if few: E=max(E,N*(N-1)//2-N-Q)
    V=F(N*N,8)-F(B*B,16)-N if odd else 0
    second=goal+Z+Y-l+min(F(4*prices[min(50,100*i//N),t]+3*t*N,400)-F(t,100)*E-F(100-2*t,100)*V for t in range(51))
    return min(first,second)
def prove(box,odd=None,few=False):
    if odd is not None and box[1][0]+box[2][0]>N:return (0,0)
    args=sum(box,())
    val=short(*args) if odd is None else many(*args,odd,few)
    if not isinstance(val,F): raise TypeError(val)
    if val<goal:return (1,val)
    d=max(range(len(box)),key=lambda j:box[j][1]-box[j][0])
    u,v=box[d]
    if u>=v: raise ArithmeticError((box,odd,val))
    m=(u+v)//2
    (c,x),(e,y)=[prove(box[:d]+[p]+box[d+1:],odd,few) for p in [(u,m),(m+1,v)]]
    return (c+e,max(x,y))
if __name__=='__main__':
    print("nonunit cap",stock_cap)
    for s in range(37,46):
        delta=small(s)-goal
        if delta>=0: raise ArithmeticError((s,delta))
        print("scalar",s,delta)
    for few in (True,False):
        for odd in (False,True):
            boxes=[(46,129),(130,260),(261,573)] if few else [(4,573)]
            for a,b in boxes:
                if few and a!=130:
                    if odd: continue
                    c,v=prove([(a,b),(0,409)])
                    print("few, short",a,b,c,v-goal)
                else:
                    c,v=prove([(a,b),(0,N),(0,N)],odd,few)
                    print("pitch",few,odd,a,b,c,v-goal)
