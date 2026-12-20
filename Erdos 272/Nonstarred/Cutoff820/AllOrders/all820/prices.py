from math import comb,gcd
phi=[sum(gcd(i,j)==1 for j in range(1,i+1)) for i in range(256)]
primes=[i for i in range(2,256) if phi[i]==i-1]
f=[sum((k-d)*phi[d] for d in range(2,k)) for k in range(256)]
U=[comb(k,2)-sum(comb((k+p-1)//p,2) for p in primes if p<k) for k in range(256)]
def price(a,k):
 b=a-k
 A=(a-1)**2//4
 z=max((a-1)*b-(a-2),b*U[k],comb(a,3)-(A*f[k]//(k-2) if k>=3 else 0))
 if a<=64 and k>=3 and z<2*a*a:
  for h in range(2,min(9,a)+1):
   D=(k-1)*h-a+1
   if D<=0:continue
   v=max(0,max((D*f[u]-f[k]*max(0,(u-1)*h-a+1)+u-3)//(u-2) for u in range(3,k+1)))
   z=max(z,comb(a,3)-(v*A+f[k]*sum((h-i)*(a-i) for i in range(1,h)))//D)
 return z
