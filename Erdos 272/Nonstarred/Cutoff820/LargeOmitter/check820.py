from fractions import Fraction as F
N=819
n=N+1
goal=N*n//2+1
def sq(x):return max(F(0),x)**2
def area(i,j,t):return (sq(i+j-t)-sq(i-t)-sq(j-t))/2
def phi(z,s):return sq(z-s)/2-sq(z-2*s)/4
def short(a,b,l,r):
    s=F(a-1,n)
    h=F(b-1,n)
    v=min(F(1,4),h-h*h/2)
    x=F(r,n)
    y=1-2*x
    g=F(129,200)*x*(1-x)+sum(phi(y/d,s) for d in range(2,11))
    A=1-F(l,n)-s-2*(F(1,4)-v)
    D=F(1,2)+2*v
    w=max(F(0),min(A/D,(A+s)/(D+1)))
    K=F(1,4)+A*w-D*w*w/2-sq(w-s)/2
    j=min(v+x*(1-x)+phi(y,s),K)
    alpha=F(5*n,2*a*a)
    return (g+j+alpha*(F(1,4)+v-j)+F(11,1352)+F(2,n)+F(5,4*n))*n*n+N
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
    second=goal+Z+3*N-l+min(F(4*K+3*t,400)*N-F(t,100)*E-F(100-2*t,100)*V for z,t,K in table if 100*i>=z*N)
    return min(first,second)
def prove(box,odd=None):
    if odd is not None and box[1][0]+box[2][0]>N:return (0,0)
    args=sum(box,())
    val=short(*args) if odd is None else many(*args,odd)
    if not isinstance(val,F): raise TypeError(val)
    if val<goal-1000:return (1,val)
    d=max(range(len(box)),key=lambda j:box[j][1]-box[j][0])
    u,v=box[d]
    if u>=v: raise ArithmeticError((box,odd,val))
    m=(u+v)//2
    (c,x),(e,y)=[prove(box[:d]+[p]+box[d+1:],odd) for p in [(u,m),(m+1,v)]]
    return (c+e,max(x,y))
if __name__=='__main__':
    for odd in [None,False,True]:
        box=[(83,438),(0,409)] if odd is None else [(83,438),(0,N),(0,N)]
        c,v=prove(box,odd)
        print(odd,c,v,float(v-goal))
