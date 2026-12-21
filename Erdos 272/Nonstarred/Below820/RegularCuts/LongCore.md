# A long common interval of omitters

**Pair bound.** Under the nonstarred admissibility assumptions on $[n]$, a violation of $|F|\le1+\binom n2$ for $n\ge13$ has at most $\lceil n/2\rceil$ pair members.

We give a local derivation using the [rooted resources](../../SharperNearStar.md#rooted-resources-and-few-avoiders) and a different numerical estimate for reserved pairs. This avoids an external interval-omitter theorem. All shadow notation in the argument is as in [SharperNearStar.md](../../SharperNearStar.md).

If there are more pairs, they form a star at a site $c$. Indeed an edge meeting both of two incident edges either contains their centre or completes a triangle, which cannot accommodate a fourth edge. Every omitter of $c$ contains all leaves. At most three omitters are already covered by the few-avoider bound in the same note. Otherwise any two omitters meet in an interval, since an AP of step at least two has size at most $\lceil n/2\rceil$. Their total intersection $C_0$ is an interval of size greater than $n/2$, by intersecting the pairwise intersections with a fixed omitter. Translate $c$ to zero and reflect to put $C_0$ on the positive side.

In fact the following argument works whenever at least four omitters have pairwise interval intersections and their **total** common interval has size greater than half the board, with these conditions on the entire set of omitters of $c$.

## What needs to be checked

In the [fringe and reservation proof](../../SharperNearStar.md#distinct-resources-for-the-avoiders), each noninterval omitter has a private point outside its component containing $C_0$. Every negative point in an omitter is such a private point. This pays the positive-window surplus using $\{-2d,-d\}$ as there. The interval omitters use their endpoint fringe $S$ and reserved shadow pairs $Q'$. Each reserved pair $u<v$ is positive and its open interval contains an actual interval omitter, so
$$ v-u\ge |C_0|+1>n/2. $$
The exceptional crooked members whose private defective choices all lie in $Q'$ still inject into the missing intervals with endpoints in $Q'$. Their number $z$ and the interval omitters $I$ satisfy $|I|+z\le|S|+|Q'|+1$ by the endpoint-sum chains in that proof. These steps use the common interval, pairwise interval intersections and at least four omitters. They require no estimate on the maximum deficit.

The remaining step, where the original proof used the deficit, is to show
$$ D_d+|Q'\cap P_d|\le |P_d| $$
on a line with a reserved primitive bad pair. Here $D_d$ counts rooted AP members of step $d$ and size at least four. The set $P_d$ consists of their covered noncentral pairs of absolute gcd $d$ which give a non-AP with zero. For an unaffected line use the original defect-one bound with the positive-window payment.

## New line estimate

Let $l,M$ be the attained negative and positive extents in units of $d$. The whole board gives $(l+M)d\le n-1$. If $\{id,jd\}\in Q'\cap P_d$ then
$$ 1\le i<j\le M,\qquad 2(j-i)>l+M. $$
In particular $M>l$. For $l\le1$ use the direct assignment to consecutive positive pairs and mixed pairs in [the original capacity argument](../../SharperNearStar.md#capacity-and-cancellation). A consecutive positive pair cannot be reserved since the corresponding rooted AP would miss the interval omitter inside its gap.

For $l\ge2$ the [primitive pair count](../../NearStar.md#an-independent-defect-one-proof) gives
$$ D_d-|P_d|\le J(l,M)-E(l)-E(M), $$
where $J$ counts noncoprime pairs in $[l]\times[M]$ and $E(m)=\sum_{j=1}^m\varphi(j)-m$. Even counting nonprimitive distant pairs, the reservation cost is at most
$$ Q=\binom{M-\lfloor(M+l)/2\rfloor}2\le (M-l)^2/8. $$
For $M\ge52$ apply the elementary [common-prime sieve](../../NearStar.md#an-independent-defect-one-proof), $J(l,M)\le(83/180)lM$ and $E(m)\ge97m^2/360+1/2-m$. Then
$$
 J(l,M)-E(l)-E(M)+Q
 \le -\frac{7}{180}(l^2+M^2)+l+M-1<0.
$$
Here the mixed term after expansion is $(19/90)lM$, bounded by $(19/180)(l^2+M^2)$. The last inequality uses $7M^2/180\ge2M$.

For $3\le M\le51$, the function `capacity` in [singleton.cpp](singleton.cpp) directly verifies $J+Q\le E(l)+E(M)$ in all 1,128 cases with $2\le l<M$ and $Q>0$. It counts integer pairs only.

Thus all affected lines can give up the reserved pairs. The [same final cancellation](../../SharperNearStar.md#capacity-and-cancellation) gives $|F|\le |P(F)|+1\le\binom n2+1$. The argument does not claim that a large number of leaves forces all individual omitters to be intervals.
