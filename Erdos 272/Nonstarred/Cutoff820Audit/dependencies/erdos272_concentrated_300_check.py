"""Erdos 272: rational audit for the concentrated-family cutoff n >= 300.

SCOPE: Scalar certificate, not a standalone or Lean proof of the universal
nonstarred conjecture. It relies on O'Keefe v1 (Dec. 14 2026), Lemmas 4.3,
2.2, Sections 11.1--11.6, 14.3, Proposition 23.1, and the few-avoider lemma
in Bie's manuscript. It applies if a center has p >= 2 rooted pair members
or p + T > n-1, where T is its number of rooted triple members. The
unconcentrated min-size-at-least-four branch remains unresolved here.

Extra inequalities:
  For C crooked rooted rows, P rooted ordinary AP rows of size >=3,
  and X covered exterior pairs, C+X <= binom(N,2) (we allow +N).
  If A,B are maximal arms and w a lower bound on the right endpoints,
  P-X/2 <= (A+1)(B-w+1)-binom(A+B,2)/2.
  At H=A+B its RHS is at most [H(5-2w)+(w-2)^2]/4.
  A counterexample forces P/N^2 >= rho by stock and first-contact counting,
  hence H/N >= 4*rho/(1+2e)+z-2e where w>=zN.

  For a noninterval pair of avoiders, their complement union on the N
  nonroot sites has size at least (N-2)/2. Choose q0=N-ceil(n/2) distinct
  sites in that union and partition them into disjoint subsets of their
  respective complements, of sizes t1,t2. Both subsets induce missing
  edges. If u_i sites of subset i lie in the two ordinary-omitter wings,
  at most u_i^2/4 of its missing pairs can be enclosures. Put tau=(R-k)/N.
  Thus outside-enclosure missing edges E (normalized) satisfy
    E >= sum_i [binom(t_i,2)-u_i^2/4]/N^2
      >= ((q0/N-tau/4)^2)/4-tau^2/32-e/2.
  The second inequality uses u_i<=t_i, completion of the square and
  Cauchy-Schwarz. In particular mu=m/N^2+e/2>=1/16.
  For the large-avoider range with no ordinary omitter, the same m lower
  bound and theta=.14 in Section 11.2 suffice directly.

Uniform errors use e=1/299 and log(100)<4.61.
All comparisons are rational; floats only display terminal margins.
Run: python erdos272_concentrated_300_check.py
"""
from math import comb, factorial
from fractions import Fraction as F
n0=300
e=F(1,n0-1)
sig0=F(7,100)
sig1=F(1,2)+15*e
log=F(461,100)
target=-e/4
assert sum(log**j/factorial(j) for j in range(26))>100
assert sum(F(7)**j/factorial(j) for j in range(26))>500
assert F(354,1000)**2>F(1,8)
assert F(14,100)/2>4*e
Zs=[0,2,8,11,14,19,21,27,34,100]; Th=[14,17,22,25,28,33,35,42,50]; Ks=[120,100,140,140,150,160,150,150,140]
def pos(t):return max(t,F(0))
def A(i,j,t):return (pos(i+j-t)**2-pos(i-t)**2-pos(j-t)**2)/2
def clamp(t,l,r):return max(l,min(t,r))
def amax(l,r,total,t):
 l=min(l,total);r=min(r,total); i=clamp(total/2,l,r);return A(i,total-i,t)
def medium_upper(box,opp,col,ord):
 (xl,xr),(zl,zr),(sl,sr)=box
 if xl+zl>1:return -1,-1
 b=1-xl; z=zl
 t=sl-e/2; D=int(1/(sl-e)); err=e*e/8
 X=(x:=clamp((1-z)/2,xl,xr))*(1-z-x)
 As=[amax(zl/d,zr/d,b/d+e,t)+err for d in range(1,D+1)]
 # A_d as defined total b/d+e; i=z/d
 Ss=[A(F(1,2*d)+e,F(1,2*d)+e,t)+err for d in range(1,D+1)]
 if not opp and D>=2:Ss[1]=0
 O=As[0] if ord else 0; Z=sum(max(a,s) for a,s in zip(As[1:],Ss[1:]))
 G=F(129,200)*X+e*((1-z)*log+F(1,2))+sum(max(a,s-X/F(d*d)) for d,(a,s) in enumerate(zip(As[1:],Ss[1:]),2))
 J=X+(1-z)*e+e*e
 v=sr-sr*sr/2
 w=(zl/e).__ceil__()
 extra=F(5,4)*e+e*e if w==0 else F(3,4)*e+e*e/4 if w==1 else e/4 if w==2 else 0
 # Counterexample forces enough ordinary rooted rows to use a sharper weighted stock bound.
 rho=pos(F(1,2)-G-O-v-F(5,2)*e)
 Hlow=max(zl,4*rho/(1+2*e)+zl-2*e)
 if rho>0 and zl>F(5,2)*e:
  extra=min(extra,-(2*zl-5*e)*Hlow/4+zl*zl/4)
 joint=min(J+v,F(1,4)+v/2+e/4+extra)
 U1=G+O+joint+F(9,4)*e-F(1,2)
 Q=amax(zl,zr,b,sl) if ord else 0
 theta=F(Th[col],100); K=F(Ks[col],100)
 mu=(1-sr)**2/2
 f=mu-min(Q,pos(1-sr-xl)**2/4)
 V=pos(F(1,8)-b*b/16-e) if opp else 0
 U2=Z+e*(K+3*theta/4-xl-F(1,4))+e*(1+2*(1-sl)**2)-theta*(f-e/2)-(1-2*theta)*V
 if ord:
  # floors cost at most half in normal case; odd index count >= L/4-1/4 in opposite case.
  g=pos(xl/(4 if opp else 2)-e/2)
  U2-=(1-theta)*e*g
 else:
  U2-=e*(1-xr)
 # If the second inequality does not exclude, its negative slope limits mu.
 if U2 >= target:
  mumax=min(F(1,2),(1-sl)**2/2+(U2-target)/(theta/2-4*e))
  U1-=e*(2-4*mumax)
 return U1,U2
cnt=0; maxdepth=0; pending=[]; margins=[]
for c in range(9):
 for opp in [False,True]:
  for ord in [False,True]:pending.append((((F(0),F(1)),(F(Zs[c],100),F(Zs[c+1],100)),(sig0,sig1)),opp,c,ord,0))
while pending:
 box,opp,c,ord,depth=pending.pop();cnt+=1
 a,b=medium_upper(box,opp,c,ord)
 if min(a,b)<target:
  margins.append(min(a,b));maxdepth=max(maxdepth,depth);continue
 if depth>55 or cnt>500000:
  raise AssertionError((n0,c,opp,box,a,b,target,cnt))
 j=max(range(3),key=lambda i:(box[i][1]-box[i][0],i));l,r=box[j];mid=(l+r)/2
 for p in [(l,mid),(mid,r)]:
  B=list(box);B[j]=p;pending.append((tuple(B),opp,c,ord,depth+1))
else:print('PASS intermediate-size boxes:',cnt,len(margins),maxdepth,float(max(margins)),float(target))


def high_upper(box,c):
 (xl,xr),(zl,zr),(sl,sr),(tl,tr)=box
 b=1-xl
 if xl+zl>1 or b<sl:return -1
 theta=F(Th[c],100);K=F(Ks[c],100)
 beta=F(1,4)+min(F(1,2),xr,1-xl)
 # upper bound on number of noncore sites in the positive union
 tau=min(b,2*(b-sl),tr)
 if tl>tau:return -1
 Q=amax(zl,zr,b,sl)
 # f monotone. lower bound at mu=max((1-sr)^2/2,1/16)
 mu=max((1-sr)**2/2,F(1,16))
 root=max(1-sr,F(354,1000))
 f=mu-min(Q,pos(root-xl)**2/4,tau*tau/4)
 # f uses tau upper for Q: E>=mu - Q - e/2.
 # Optimize the contribution of mu jointly with the wing-length bound.
 Q2=min(Q,tau*tau/4)
 q=F(1,2)-e
 Epair=(q-tau/4)**2/4-tau*tau/32
 E2=max((xl+tl)**2/2-tl*tl/4,Epair)
 mu2=max(mu,E2+Q2)
 H2=4*e*mu2-theta*max(mu2-Q2,E2)
 g=pos((xl+zl)/2+min(xl,zl)-F(5,2)*e)
 # p+y-N <=4mu*N, monotone in mu after theta f deduction.
 return e*(K+theta*beta+tau-(1-theta)*g+theta/2)+min(4*e*mu-theta*f,H2)
pending=[];cnt=0;leaves=0;maxval=-100
for c in range(9):pending.append((((F(0),F(1,2)),(F(Zs[c],100),F(Zs[c+1],100)),(F(1,2),F(4,5)),(F(0),F(1))),c,0))
while pending:
 box,c,dep=pending.pop();cnt+=1
 U=high_upper(box,c)
 if U<0:
  leaves+=1;maxval=max(maxval,U);continue
 if dep>60 or cnt>1000000:raise AssertionError((n0,c,box,float(U),cnt))
 j=max(range(4),key=lambda i:(box[i][1]-box[i][0],i));l,r=box[j];mid=(l+r)/2
 for p in [(l,mid),(mid,r)]:
  B=list(box);B[j]=p;pending.append((tuple(B),c,dep+1))
print('PASS large-avoider boxes:',cnt,leaves,float(maxval))

# Small-avoider stock bounds, and the s<=3 exclusion without concentration.
worst = -10**9
for n in range(300,1000):
    N=n-1
    s=(7*N-1)//100
    G=sum((2+N//d)**2//4-3 for d in range(1,N//2+1))
    D=comb(n,2)+1
    upper=max(G+3*(n-2)+4*N,
              G+s*(n-2)-comb(s,2)+3*N,
              G+N+9*(n-2))
    assert upper<D,(n,upper,D)
    worst=max(worst,upper-D)
# For n>=1000, use (14.3) and monotonicity of (a+log(n/2))/n.
assert F(329,800)+F(7,100)+F(11,1000)<F(1,2)-F(1,2000)
assert F(329,800)+F(17,1000)<F(1,2)-F(1,2000)
# Large avoiders, no ordinary omitter. m/N^2 >= 1/16-e/2.
assert (F(14,100)-4*e)*(F(1,16)-e/2)>e*(F(120,100)+F(14,100)*F(3,4))
print('PASS small-avoider checks, maximum excess:',worst)
print('PASS all scalar checks for concentrated families at n >= 300.')
# Additional reduction for n>=676: when the size>=4 subfamily has a site
# with no omitter smaller than 27*sqrt(n)/20, Section 10.2's actual cardinality
# estimates (without the 5/(4n) target-comparison surcharge) are < .497 n^2.
for z in (F(27,20),F(8,5)):
    val=5/(12*z*z)+z**4/75+z/26-z*z/1352+F(129,800)+F(27,4*676)
    assert val<F(497,1000)
assert F(1448485973897,2985900044400)+F(31,4*676)<F(497,1000)
assert F(129,800)+F(1,4)+F(1,16)-F(1,512)+F(31,4*676)<F(497,1000)
assert F(497,1000)<F(1,2)-F(3,2*676)
print('PASS n>=676 large-minimum-omitter min-size-four reduction.')
