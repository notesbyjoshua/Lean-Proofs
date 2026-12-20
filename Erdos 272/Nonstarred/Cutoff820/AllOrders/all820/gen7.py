from prices import price
v=[19*min(5,i)*256**2//100 for i in range(1,8)]
out={}
for a in range(255,6,-1):
 z=[price(a,k) for k in range(2,a)]
 v=[min(v[j-1],min(z[:max(0,a-j-1)],default=v[j-1])) for j in range(1,8)]
 assert v==sorted(v)
 out[a]=v
for i in range(7,163):print(*out[i])
