"""Conditional exact box comparisons. Variables are divided by N=n-1."""
from fractions import Fraction as F
e=F(1,819)
zeta=F(129,200)
from discounts import catalogue
table=list(catalogue())
def sq(x):return max(F(0),x)**2
def area(i,j,t):return (sq(i+j-t)-sq(i-t)-sq(j-t))/2
def phi(z,s):return sq(z-s)/2-sq(z-2*s)/4
def short(a,b,l,r):
    # Here x is divided by n, and sigma=(s-1)/n.
    s=(a-e)/(1+e)
    v=min(F(1,4),b-b*b/2+F(9,500))
    x=r
    y=1-2*x
    g=zeta*x*(1-x)+sum(phi(y/d,s) for d in range(2,1+int(1/s)))
    A=1-l-s-2*(F(1,4)-v)
    D=F(1,2)+2*v
    w=max(F(0),min(A/D,(A+s)/(D+1)))
    K=F(1,4)+A*w-D*w*w/2-sq(w-s)/2
    j=min(v+x*(1-x)+phi(y,s),K)
    alpha=5*(1+e)*e/(2*a*a)
    if alpha>1:raise ValueError(a)
    return min(F(167,1000),g+F(11,1352))+j+alpha*(F(1,4)+v-j)+F(19,4*820)-F(1,2)
def pitch(a,b,l,r,i,j,odd,few,off=None):
    B=1-l
    def stock(d):
        M=B/d+e
        w=min(j/d,max(i/d,M/2))
        return area(w,M-w,a-e/2)+e*e/8
    X=min(r,max(l,(1-i)/2))
    X=X*(1-i-X)
    G=zeta*X+7*e
    Z=0
    for d in range(2,int(1/(a-e))+1):
        H=F(1,2*d)+e
        S=area(H,H,a-e/2)+e*e/8 if d!=2 or odd else 0
        A=stock(d)
        if d==3 and off==False: S=0
        if off and d%3==0:
            G+=S-X/(d*d)
            Z+=S
            continue
        G+=max(A,S-X/(d*d))
        Z+=max(A,S)
    if off:
        # Remaining multiples of 3 have no genuine rows at all.
        m=int(1/(a-e))//3
        G-=X*F(1,9*(m+1))
    price=(1+(1+e)/4+5*(1+e)**3/(12*a*a))*e
    Y=price if few else min(F(511,100000),price)
    first=F(9,500)*(1+e)**2+G+stock(1)+X+e/2+b-b*b/2+Y-F(1,2)
    w=min(j,max(i,B/2))
    Q=area(w,B-w,a)
    E=((1-b)**2-e)/2-min(Q,sq(1-b-l)/4)
    if few:E=max(E,(1-3*e)/2-Q)
    V=F(1,8)-B*B/16-e if odd else 0
    second=Z+Y+min(max(0,k+3*t/4-l)*e-t*E-(1-2*t)*V for z,t,k in table if z<=i)
    return min(first,second)
def prove(box,odd=None,few=False):
    if odd is not None and box[1][0]+box[2][0]>1:return 0
    args=sum(box,())
    val=short(*args) if odd is None else pitch(*args,odd,few)
    if not isinstance(val,F):raise TypeError(val)
    if val<0:return 1
    if odd==False and not few and box[0][0]<F(1,6):
        if all(pitch(*args,odd,few,off)<0 for off in (True,False)):return 1
    d=max(range(len(box)),key=lambda j:box[j][1]-box[j][0])
    u,v=box[d]
    if v-u<F(1,20000):raise ArithmeticError(([tuple(map(float,p)) for p in box],float(val)))
    m=(u+v)/2
    return sum(prove(box[:d]+[p]+box[d+1:],odd,few) for p in [(u,m),(m,v)])
if __name__=='__main__':
    # Use a reduced price lambda*n <= min(t,n) in (10.1) and (10.3).
    for j in range(500,560,5):
        lam=min(F(1),F(2,5)*F(j,10000)**2*819**2/820)
        b=F(j+5,10000)
        val=F(167,1000)+b-b*b/2+F(9,500)+F(1,6)/lam+lam*lam/12+F(11,4*820)
        if val>=F(1,2): raise ArithmeticError((j,val))
    print('scalar 50 56',12)
    # s/N <= 1/20 and 40*s^2 >= 81*n also permit the price (81/100)*n.
    lam=F(81,100)
    extra=F(167,1000)+F(1,20)-F(1,800)+F(9,500)+F(1,6)/lam+lam*lam/12+F(11,4*820)
    if extra>=F(1,2): raise ArithmeticError(extra)
    print("square threshold margin",F(1,2)-extra)
    unit=(F(0),F(1))
    for a,b in [(56,150),(320,701)]:
        print('joint',a,b,prove([(F(a,1000),F(b,1000)),(F(0),F(1,2))]))
    for few in (True,False):
        for odd in (False,True):
            lo,hi=(150,320) if few else (60,701)
            print('pitch',few,odd,prove([(F(lo,1000),F(hi,1000)),unit,unit],odd,few))
