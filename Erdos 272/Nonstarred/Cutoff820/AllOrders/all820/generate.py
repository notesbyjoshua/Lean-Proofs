from prices import price
v=[19*i*256**2//100 for i in range(1,6)]
out={}
for a in range(255,6,-1):
 z=[price(a,k) for k in range(2,a)]
 v=[min(v[j-1],min(z[:a-j-1])) for j in range(1,6)]
 assert v==sorted(v)
 out[a]=v
for i in range(7,163):print(*out[i])
