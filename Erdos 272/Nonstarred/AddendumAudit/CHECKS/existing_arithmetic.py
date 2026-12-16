from fractions import Fraction as F
from math import gcd, prod
# For 1 <= x <= 2 use the atanh series, with an exact tail bound.
def log_unit(x):
    assert 1 <= x <= 2
    y = (x-1)/(x+1)
    a = sum(2*y**(2*j+1)/F(2*j+1) for j in range(24))
    b = a+2*y**49/(49*(1-y*y))
    return a,b
def log_bounds(x):
    x=F(x); k=0
    while x>2: x/=2; k+=1
    while x<1: x*=2; k-=1
    l,u=log_unit(x); a,b=log_unit(F(2))
    return l+min(k*a,k*b),u+max(k*a,k*b)
# Rigorous endpoint rational enclosures for n^(1/3), n^(3/7).
n=1220000
lo3,hi3=F('106.85297'),F('106.85298')
lo7,hi7=F('405.91951'),F('405.91952')
assert lo3**3<n<hi3**3 and lo7**7<n**3<hi7**7
H=F('15.015'); L=H-1
lnlo,lnhi=log_bounds(F(n))
assert 14<lnlo<=lnhi<L
assert F('.01')*lo3>1 and F('.003')*lo7>1
assert F('5.71')*hi3<F('4.8')*lo7
assert F('5.7')*lo3>50 and n//200>=50
m0l,m0u=F('.0145')*lo3**2,F('.0145')*hi3**2
assert m0l>F(1000,7) # L=m-1-2floor(.055m)>=.883m
v0,v1=F('5.7')*lo3,F('5.71')*hi3
t0,t1=F('4.8')*lo7,F('4.803')*hi7
k=F('.883')
e=lambda logt: (F('.82')+F(4,15)*logt)**2/2+2*L
et,eN=e(log_bounds(t1)[1]),e(L)
delta=F('.08875')-(H+F('1.5'))/n
# Constants of harmonic-free band estimate and prime reciprocal bound.
def C(k,f,s):
    return (3+log_bounds(4)[1]+2*log_bounds(5/k)[1])/k+(f+F(2,s))/k**2
assert C(F('.6'),F('.2'),50)+C(F('.92'),F('.04'),250)/4<F('17.2')
A=[7,11,13,17,19,23,29,31]
assert F(1,2)+F(1,3)+F(1,5)+sum(F(1,a)-log_bounds(a)[0]/30 for a in A)<F('.82')
assert (3+log_bounds(2)[1]+2*log_bounds(t1/(k*m0l))[1])/k+F('.055')/k**2+2/(k*k*m0l)<F('10.15')
assert delta*n/m0u-eN-v1>F('5.36')
assert delta-10*n/v0**3-F('17.2')/v0-eN/n>F(1,200)
u=F(n,200)-1
assert delta-10*n/u**3-F('17.2')/u-eN/n>F(1,12)
lo=delta-10*n/t0**3-F('17.2')/t0
err=v1/(F('.055')*n)+F('.055')*H/(k*n)
hi=max(m0u*et/n+F('10.15')/m0l,v1*et/n+F('10.15')/v0)+err
assert lo>F('.07825') and hi<F('.07476')
s=F(n,12)-1; l=s-2000
H12=sum(F(1,d) for d in range(1,13))
a12=sum(F(1,d*d) for d in range(1,13))
assert n/l<F('12.25') and H12<F('3.104') and a12<F('1.565')
assert a12+F(2,25)<F('1.645')
assert 2*n*n/(s*s*1001)+12+n/l*(3*H12-F(11,6))+F(12*1002)/l<105
assert (200+eN+4*H+36*H*H)/n+F(1,2*n)<F(1,80)
JH=H*H/2+H-F(1,2)
M=111+12*H+3*JH+eN
R=F('1.565')/F('.119')*(M+F('.5'))+F('106.565')+F('3.104')*(1+F(1,n))+F(12,n)
a=1/F('.212')
ratio=((1+a)*R+a*(F('3.54')*H+1)+H+eN)/n
assert M<712 and R<9471 and ratio<F('.04464')
assert (F('.3')-F(1,n))*(F('.3')-F(2,n))/2>F('.04499')
# Exact rational near-star checks and prime-sieve constants.
N=54; Phi=[0]*(N+1); J=[[0]*(N+1) for _ in range(N+1)]
for m in range(1,N+1):
    Phi[m]=Phi[m-1]+sum(gcd(i,m)==1 for i in range(1,m+1))
    for j in range(1,N+1):
        J[m][j]=J[m-1][j]+J[m][j-1]-J[m-1][j-1]+(gcd(m,j)>1)
for m in range(2,26): assert 4*Phi[m]>=m*m+2*m
count=0; equality=[]
for t in range(2,24):
    for l in range(2,t+1):
        for M in range(7*t//3+1,55):
            v=J[l][M]-Phi[l]+l-Phi[M]+M+t*(t+1)//2
            assert v<=0; count+=1
            if v==0: equality.append((t,l,M))
assert (count,equality)==(4306,[(2,2,5),(2,2,6)])
P=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47]; K=prod(P)
assert prod(1-F(1,p*p) for p in P)>F('.6102889')
assert (sum(F(1,k*k) for k in range(48,1001)
            if gcd(k,K)==1)+F(1,2000)<F('.004251'))
assert prod(1+F(1,p) for p in P)+prod(1-F(1,p) for p in P)-2<F('2.54')
assert 1-F('.645')**2>(F('.645')+F('.119'))**2
print('All exact arithmetic checks passed.')
print('Endpoint bounds:',float(lo),float(hi),float(ratio))
