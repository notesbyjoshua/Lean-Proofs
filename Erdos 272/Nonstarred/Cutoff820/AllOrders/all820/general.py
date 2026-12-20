from fractions import Fraction as F
from math import isqrt,comb,factorial
from small import S,stock,V,G
N=819
n=820
def sq(x):return max(F(0),x)**2
def area(i,j,t):return (sq(i+j-t)-sq(i-t)-sq(j-t))/2
def phi(z,s):return sq(z-s)/2-sq(z-2*s)/4
def few(a,b,l,r):
    v=min(F(1,4),b-b*b/2)
    y=1-2*r
    g=F(129,200)*r*(1-r)+sum(phi(y/d,a) for d in range(2,17))
    A=1-l-a-2*(F(1,4)-v)
    D=F(1,2)+2*v
    w=max(F(0),min(A/D,(A+a)/(D+1)))
    K=F(1,4)+A*w-D*w*w/2-sq(w-a)/2
    j=min(v+r*(1-r)+phi(y,a),K)
    alpha=min(F(1),F(5,2*n)/a**2)
    return g+j+alpha*(F(1,4)+v-j)+F(11,1352)+F(19,4*n)-F(1,2)
table=[(0,14,120),(2,17,100),(8,22,140),(11,25,140),(14,28,150),(19,33,160),(21,35,150),(27,42,150),(34,50,140)]
def many(a,b,l,r,i,j,odd):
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
    first=G+stock(1)+X+N+1+b*N-F(b*b,2)+3*N
    w=min(F(j),max(F(i),F(B,2)))
    Q=area(w,B-w,F(a))
    E=F((N-b)**2-N,2)-min(Q,F(sq(N-b-l),4))
    V=F(N*N,8)-F(B*B,16)-N if odd else 0
    second=Z+3*N-l+min(F(4*K+3*t,400)*N-F(t,100)*E-F(100-2*t,100)*V for z,t,K in table if 100*i>=z*N)
    return min(first-F(N*(N+1),2),second)/N**2
def split(box,odd=None,depth=0):
    if odd is not None and box[1][0]+box[2][0]>N:return (0,-1)
    args=sum(box,())
    val=few(*args) if odd is None else many(*args,odd)
    if not isinstance(val,F): raise TypeError(val)
    if val<0:return (1,val)
    if depth>=65:raise ArithmeticError((box,odd,float(val)))
    d=max(range(len(box)),key=lambda j:box[j][1]-box[j][0])
    u,v=box[d];m=(u+v)/2
    (c,x),(e,y)=[split(box[:d]+[p]+box[d+1:],odd,depth+1) for p in [(u,m),(m,v)]]
    return (c+e,max(x,y))
if __name__=='__main__':
 for odd in [None,False,True]:
    box=[(F(1,16),F(1)),(F(0),F(1,2))] if odd is None else [(F(17*N,200),F(502*N,1000)),(F(0),F(N)),(F(0),F(N))]
    print(odd,split(box,odd))
