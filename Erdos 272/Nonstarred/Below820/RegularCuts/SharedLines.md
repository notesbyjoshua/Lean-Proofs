# Paying for several exterior classes together

Use the [regular interval notation](RegularIntervals.md). Write $p=b-1$ for the number of secondary labels. This section bounds their crooked rows collectively. No regularity assumption on the complement is needed for the new bound. It is useful even when the exterior comprises two separate intervals.

Let $t$ be the shortest singleton-exterior trace size and choose its label as primary. If no singleton-exterior class occurs, there are no secondary rows. Otherwise every secondary crooked row meets this fixed test on the board and has at least $k=\max(2,s,t)$ board sites. Set
$$
 D_1=\lfloor (N-1)/(k-1)\rfloor,\qquad D_2=\lfloor (N-1)/(2(k-1))\rfloor.
$$
For a fixed pitch $d$, the consecutive edges of crooked traces in each label are disjoint by the [packing argument](TwoSites.md#a-common-line-for-several-classes). The following counts use only crooked traces.

* For $d>D_1$ none occur.
* For $D_2<d\le D_1$, at most $\max(p,t)$ occur. If just one label occurs, each test site supports at most one trace. Two through that site would need opposite directions and combined span at least $2(k-1)d$. With several labels all are on one residue line, and only one per label fits by the same span bound.
* For $d\le D_2$, at most $\max(2p,p-1+2t)$ occur. A single label allows at most two per test site. With several labels we have one line. If each label is internally intersecting, its intervals share a pivot and at most two edge-disjoint traces can use it. Otherwise two intervals in one label are disjoint as sets of sites. Every other label must cross the gap between them, so each has at most one trace, by disjointness of assigned edges. The first label still has at most $2t$.

Put $A(t)=\max(2p,p-1+2t)$ and $B(t)=\max(p,t)$. Since $A\ge B$, the total is at most
$$
 B(t)D_1+(A(t)-B(t))D_2
 \le (N-1)\frac{A(t)+B(t)}{2(k-1)}
 \le (N-1)\frac{A(r)+B(r)}{2(r-1)},\qquad r=\max(2,s).
$$
For $t\le r$ use monotonicity of the numerator. For $t\ge r$ each affine term divided by $t-1$ is nonincreasing, hence so are the maxima. For $p\ge3$ this gives at most $3p(N-1)/2$ uniformly in both minima. This replaces the earlier $9p(N-1)/4$ at small $s$. For $s\le2$ include another $n-1$ for possible remaining pairs. Then use the smaller of this whole allowance and the old one.

## Improved sufficient orders

The endpoint and both-regular columns take the board at an end. The last column allows arbitrary position. Widths one and two use the [endpoint](Endpoint.md) and [two-site](TwoSites.md) proofs. A dash means no entry supplied here.

| Exterior size | Endpoint | Both parts regular | Any position |
|---:|---:|---:|---:|
|1|13|13|13|
|2|13|13|13|
|3|128|128|152|
|4|182|174|206|
|5|255|222|287|
|6|342|260|378|
|7|441|310|495|
|8|572|347|616|
|9|723|398|765|
|10|–|434|–|
|11|–|483|–|
|12|–|522|–|
|13|–|572|–|
|14|–|608|–|
|15|–|662|–|
|16|–|698|–|
|17|–|747|–|
|18|–|788|–|

Run `python3 -B shared_lines.py`. The [replay](shared_lines.py) uses the original rectangle proof with the new secondary function. It checks the additional ranges up to the previous table or 819 for new entries, in 1,583 terminal rectangles. For fixed $N$ the new allowance decreases weakly in $s$, and for fixed $s$ it increases weakly in $N$. Thus the rectangle endpoints from the original proof are valid. The higher-order coverage and external inputs are unchanged.

For example at 700 every single cut giving two regular parts has at least 17 sites on each side in a violation. At $n=100,b=49,s=2$ the new secondary allowance by itself is 3,699, still larger than $L(49)=576$. This is an obstruction to the estimate, with no family exhibiting that cost asserted.
