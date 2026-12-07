# Exact upper bound with a three-point double transversal

A double transversal $W$ meets every member of $F$ in at least two points. If $F$ is nonstarred admissible on $[n]$, $n\ge3$, and has a three-point double transversal, then
$$
 |F|\le \binom n2+1.
$$
The proof uses a finite integer count for $6\le n\le499$ and an analytic tail. The count works with arithmetic progressions, defective triples, and pairs of incompatible resources.

## Witness catalogue for non-APs

Fix $a<b$, let $m=b-a$, and translate $a$ to zero. A non-AP member containing this pair has a private defective triple in the following catalogue.

1. **The pair occurs in a defective triple.** Enumerate non-AP triples $\{a,b,z\}$ in $[n]$.
2. **Every hull through $a,b$ is present and the restriction to $[a,b]$ is an AP.** Let its step be $d\mid m$. Every offset $z-a$ is divisible by $d$ because the hull through $a,b,z$ contains the point $a+\gcd(m,|z-a|)$ in $[a,b]$. If $d=m$, the hulls through $a,b,z$ for extreme $z$ would fill an AP of step $m$. Otherwise some triple $\{a,a+d,z\}$ is defective, as the hulls for all such triples would fill the step-$d$ AP. Its point $z$ lies outside $[a,b]$. Furthermore $\gcd(m,|z-a|)>d$, because equality would already put the hull in the AP through $a,b,z$ that is present in the member. Enumerate exactly these necessary candidates for each proper divisor $d$, skipping any triple that is itself an AP.
3. **Every hull through $a,b$ is present and the restriction is a non-AP.** For each $d\mid m$, consider the step-$d$ AP from $a$ to $b$. The union of those present is precisely the restriction, since the progression of step $\gcd(m,z-a)$ is present for every inner point $z$ of the member. Hence the set of present steps is not gcd-closed. Choose incomparable $d,e$ whose gcd $g$ is absent from that set. The point $a+g$ is missing, or its hull with $a,b$ would give the absent progression. Thus $\{a,a+d,a+e\}$ is defective. Enumerate one candidate per incomparable pair.

These triples are private by the AP hull property. For $W=\{a,b,c\}$, take the union $\mathcal W$ of the three catalogues. All non-AP members inject into $\mathcal W$, as each contains at least one anchor pair and can choose a private witness for that pair. This union also accounts for witnesses that qualify at more than one anchor pair.

## AP catalogue and forbidden combinations

Let $\mathcal A$ consist of all APs of size at least three in $[n]$ that contain at least two points of $W=\{a,b,c\}$, where $a<b<c$. Write
$$
 P(a,b)=\sum_{d\mid b-a}
    \left(\left(\left\lfloor(a-1)/d\right\rfloor+1\right)
          \left(\left\lfloor(n-b)/d\right\rfloor+1\right)-\mathbf 1_{d=b-a}\right).
$$
For each step the two factors choose the extensions of the central AP through $a,b$, starting and ending on the line. The subtraction removes the pair itself when its gap equals the step. The number of APs through all three is
$$
 T(a,b,c)=\sum_{d\mid\gcd(b-a,c-b)}
    \left(\left\lfloor(a-1)/d\right\rfloor+1\right)
    \left(\left\lfloor(n-c)/d\right\rfloor+1\right).
$$
Consequently $|\mathcal A|=P(a,b)+P(a,c)+P(b,c)-2T(a,b,c)$. At most three pair members are possible because a pair must be contained in $W$.

If $A\in\mathcal A$ contains $T\in\mathcal W$, its presence excludes use of $T$ as the private witness of a non-AP member. For a matching of $k$ such incidences, each matched AP–witness combination loses at least one of its two slots. Since all APs and all witnesses in the matching are distinct, this gives
$$
 |F|\le 3+|\mathcal A|+|\mathcal W|-k .
 \tag{1}
$$
The certificate only uses a lower bound on $k$, witnessed by a matching. It does not require an optimality claim.

Independently the number of AP members of length at least three is at most
$$
 S(n)=\sum_{1\le d\le(n-1)/2}\left(\left\lfloor\frac{(\lfloor(n-1)/d\rfloor+2)^2}{4}\right\rfloor-3\right).
$$
On each step line the APs share a residue class and are pairwise intersecting intervals in that class. They therefore contain a common point. In a line of $s\ge3$ points, an interior common point admits at most $\lfloor(s+1)^2/4\rfloor$ intervals through it, from which the singleton and its two adjacent pairs are removed. For an endpoint there are only $s-2$ eligible intervals, also within the stated bound. Use the minimum of $3+|\mathcal W|+S(n)$ and (1). Before computing any matches, the union can be bounded by the sum of its three individual sizes.

## Finite verification and analytic tail

The C++ checker begins with the original fixed-pair bounds and tests the position-independent bound using three compatible gaps $x,y,x+y$. When this proves the row, no anchor positions need to be generated. Otherwise it checks the full anchor range. The last unresolved exact row in the old count is $n=73$. The last unresolved row is $n=35$ using the union $\mathcal W$ alone and $n=5$ with matching savings. The independent Python check constructs progression masks directly and augments matchings in the opposite orientation. It verifies every anchor triple for $6\le n\le73$. See the [certificate manifest](CertificateManifest.md).

For the tail, each old fixed-pair count is at most $n(H_n+3)$. Indeed the first catalogue has at most $n-2$ triples, the second has at most $\sum_{d\mid m} n/d$ before any of the new filters, and the third has at most $\binom{\tau(m)}2\le2m$, by pairing divisors about $\sqrt m$. Also $S(n)\le5n^2/12+nH_n$, by expanding the square and using $\sum_{d\ge1}d^{-2}=\pi^2/6<5/3$. Thus $|F|\le5n^2/12+n(4H_n+10)-1$ using even the general $n-1$ bound on pair members. For $n\ge500$, $n/12\ge4(1+\log n)+21/2$. At 500 use $\log500<13/2$, which follows from $\sum_{j=0}^8(13/2)^j/j!>500$. The difference increases for $n\ge500$. This proves the desired upper bound on the tail.

The general elementary proofs for $n=3,4,5$ are in the [research log](ResearchLog.md#threshold-elimination). In particular they cover the $n=5$ row where the counting bound can still be 12.

## Consequence for the residual search

A point pair is a transversal if every member meets it. A triple of points is a double transversal exactly when all three of its pairs are transversals. Hence a counterexample to $|F|\le\binom n2+1$ has a triangle-free graph of two-point transversals for every $n$. In particular, its actual pair members form a star if the family has at least two pair members. Any actual pair is a transversal, and pair members are pairwise intersecting, so the only other possible pattern of three edges would be a triangle.
