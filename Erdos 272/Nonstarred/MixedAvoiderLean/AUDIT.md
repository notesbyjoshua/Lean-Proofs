# Refined mixed-family audit

This audit concerns Sections 6.1–6.2 and 9.2–9.4 of the December 12 manuscript. Fix \(n\ge1{,}220{,}000\), a counterexample of cardinality at least \(\binom n2+2\), and a center \(c\) whose avoiders all have size greater than \(n/12\). Write \(H=1+\log n\), \(\alpha=\sum_{d\ge1}d^{-2}<1.645\), and \(e=(.82+(4/15)\log n)^2/2+2\log n\). This audit checks the mixed-family deduction from the preceding large-member and hitting-witness bounds. It does not rely on the baseline \(2^{112}\) contradiction or on the proposed \(1{,}220{,}000\) conclusion.

## Common input and large non-AP avoiders

The input from (23)–(24) is a *selection* lemma. For the given actual avoider, outside at most \(ne\) exceptions, every rooted non-AP has a distinct pair which hits that avoider and whose triple with \(c\) is defective in its owner. Because another member containing that triple would force its hull into the owner, a rooted AP can never contain a selected triple. This applies to rooted non-AP triples as owners. The exception and deletion counts may overlap, since they are paid as upper bounds.

For (30) set \(s_0=\lfloor n/12\rfloor\), \(h=1000\), \(L_0=s_0-2000\). The weighted-gap case (18) costs at most \(2n^3/[s_0^2(1001)]\). In the selected-core case (20) uses \(L_0\) usable gaps. The core itself has at least \(s_0+1-h\) points, more than \(2h+2\). Its step is at most \(n/L_0<12.25\), hence at most 12. In (20) use \(4n\) for steps 1–3, \(n^2/(L_0d)\) for steps 4–12, and replace the run length by \(n/d+1\). After division by \(n\), this gives
\[
  2(n/s_0)^2/1001+12+(n/L_0)(3H_{12}-11/6)+12024/L_0 .
\]
The uniform bounds \(n/s_0\le12.001\), \(n/L_0\le12.25\), \(12024/L_0\le.121\) follow by multiplying through by the positive denominators using \(s_0\ge n/12-1\). With \(H_{12}<3.104\) the displayed quantity is less than 105. Every non-AP avoider is in this size class. An AP avoider with \(k>n/12\) terms has positive step \(d\) with \((k-1)d\le n-1\), hence step at most 12 at this cutoff. If there are no AP avoiders, \(105n\) suffices directly for (32).

The later [weighted-gap audit](../OneSidedAllocationLean/README.md#correction-to-the-written-weighted-gap-argument) corrects the literal consecutive-run reading of (18). Longest AP subsets yield the needed dichotomy and usable-gap bound. Lean checks both branches and the full (30) bound under that formulation.

## Straddling branch

Assume all AP avoiders straddle \(c\) and at least one exists. Choose one such \(B\) and charge rooted non-APs by selected pairs hitting \(B\). All bounds may extend \(B\) to its full residue class.

**A step \(k\ge3\) occurs.** Let \(T\) count the noncentral points in the attained unit-step interval, \(U=n-1-T\), and let \(a,b\) count the points of the marked residue inside and outside. Each of the two domains is a union of at most two intervals, so \(a\le T/k+2\) and \(b\le U/k+2\). Strictly inside the unit window a same-side pair is in the rooted AP that attains that side and cannot be selected. Mixed selected pairs and mixed rooted AP endpoint cells are disjoint and number at most \(T^2/4\) together. There are at most \(T\le n\) one-sided step-one rooted APs. A straddling step-one avoider is impossible.

The outside crossing count is \(aU+bT-ab\). The exact exterior count is \(bU-b^2/2-b/2\), which is bounded above by \(bU-b^2/2\). Put \(a_0=T/k,\ b_0=U/k\). The difference for the crossing count is \((a-a_0)(U-b)+(b-b_0)(T-a_0)\le2(T+U)\). For the exterior upper polynomial the difference is \((b-b_0)(U-(b+b_0)/2)\le2U\). These are upper bounds, so they require only the upper residue discrepancy. The leading outside count is \((1/k-1/(2k^2))(2TU+U^2)\). For \(k\ge3\) its coefficient is at most \(5/18\), which also dominates \(1/4\) from the inside cell count. The other APs of length at least three have step at least two and by the fixed-step count contribute at most \((\alpha-1)n^2/4+nH\le n^2/6+nH\). Pair members contribute at most \(n\), by the star-or-triangle argument. Including \(105n\) non-AP avoiders and \(ne\) exceptions bounds the total by
\[
  (4/9)n^2+n(111+H+e).
\]
Even allowing an extra \(n\) in the sum of fixed-step AP counts gives \(112+H+e\), which fits the common budget.

**Every AP avoider has step two.** Each is in the parity opposite to \(c\), so no rooted AP of step two meets it. Moreover, a hitting pair cannot have *any even* offset gcd, since both endpoints would have the parity of \(c\). For the upper bound discard step two and retain all other steps, which is a valid overcount. For each \(d\ne2\) use the attained signed window of its rooted APs of length at least three, with original-coordinate span \(T_d\) and \(U_d=n-1-T_d\) exterior positions. In the window, selected pairs of gcd \(d\) lie on the step-\(d\) lattice. Same-side slots are forbidden by the AP attaining that side, and a mixed endpoint cell cannot count both a rooted AP and a defective pair. The mixed capacity is at most \(T_d^2/(4d^2)\) and the one-sided count fits \(2n/d\). For outside pairs the two domains have at most two intervals each after removing zero. The cross and exterior gcd estimates cost at most \(24nH/d\) together, with the exterior ordered count halved. The leading total at a step is at most \(n^2/(2\alpha d^2)\) since
\[
 \alpha T_d^2/4+T_dU_d+U_d^2/2
 \le (T_d+U_d)^2/2\le n^2/2 .
\]
Summing over \(d\ne2\) subtracts \(1/(8\alpha)\) from the coefficient \(1/2\). The step-two avoiders have a common point on a parity lattice of length at most \((n+1)/2\). The endpoint rectangle bounds their number by \(n^2/16+2n\). Pairs, exceptions and non-AP avoiders bring the total to at most
\[
 (1/2-1/(8\alpha)+1/16)n^2+n(108+2H+24H^2+e).
\]
The leading coefficient is at most \(1/2-1/80\) using \(\alpha\le5/3\). Both straddling errors are within \(n(200+e+4H+36H^2)\). The existing uniform inequality makes this less than \(n^2/80-n/2\), contradicting the assumed cardinality. The refined straddling deduction therefore passes the written audit under the preceding selection and large-member estimates.

### Alternative step-two count using parity

The same parity argument excludes every rooted AP of even step, since all points of such an AP have the parity of its center. This allows the unit-window argument alone to count all selected witnesses. Using the opposite-parity residue as the mark gives leading outside coefficient \(3/8\), which dominates the inside coefficient \(1/4\). Including the one-sided unit-step cells, the combined contribution is at most \(3n^2/8+5n\).

For odd steps at least three, put \(d=2j+1\). For \(j\ge1\), \((2j+1)^{-2}\le[4j(j+1)]^{-1}\). At \(j=1\) retain the exact improvement \(1/8-1/9=1/72\). Telescoping gives total weight at most \(17/72\). The higher rooted APs therefore cost at most \(17n^2/288+nH+n\), and the step-two avoiders at most \(n^2/16+2n\). The full leading coefficient is \(3/8+17/288+1/16=143/288\), with error at most \(n(114+H+e)\). For \(x=\log n\ge0\), expansion gives \(10(H+e)\le200+e+4H+36H^2+1/2\). The verified uniform budget thus gives \(H+e<n/800\), and \(114+1/2+n/800<n/288\) at this cutoff. This proves the straddling step-two contradiction with the same selection and large-member premises and bypasses the gcd error calculation for this branch.

## One-sided branch

Reflect if needed so one actual AP avoider lies strictly above \(c\). Take \(L\) to be the greatest min of *all* AP avoiders and \(R\) the smallest max. Pairwise intersection makes \(c<L\le R\le n\), even if other AP avoiders straddle. Use constraints from the original avoiders attaining \(L\) and \(R\) after deleting members from the count. Put \(q=L-c,\ r=R-L,\ x=n-R\) and use \(C=[1,c],Q=(c,L],J=(L,R],X=(R,n]\). Delete APs with an endpoint at \(c,L,R\), at cost \(3nH\). Delete non-AP root witnesses using \(L,R\), at cost at most \(2n\) by distinctness. The remaining rooted non-APs outside the exceptions have a witness pair in \(J\cup X\) because they hit the avoider starting at \(L\) and cannot use \(L\). Choose first by touching \(J\), then by joining \(C\cup Q\) to \(X\), then by smaller gap. In asserting that a preferred triple's hull is present, compare only eligible pairs with a point in \(J\cup X\). All the Class 1 and 2 replacements have this property. If an owner has a defective triple using a deleted endpoint, it can be removed before making this choice. Injectivity among such owners follows from choosing a witness using a deleted endpoint.

The leading six-class counts and their errors are as follows.

1. For \(X,X\) choose the closest noncentral point to \(c\) outside \(X\) in the owner, which exists by intersection with the avoider ending at \(R\). Both cross alternatives have higher priority. Their hull steps must equal the distance to \(c\), or a closer point outside \(X\) appears. The hull reaching farther into \(X\) then contains the selected hull. Thus there are no selected \(X,X\) pairs.
2. A \(Q,X\) witness cannot have a restriction to its endpoints that is an AP of at least three points. The consecutive points straddling the entrance to \(X\) form a preferable pair either through \(J\) or by strictly shortening the gap. Its hull through \(c\) has step equal to their distance, since those points are consecutive in the member. Joining this hull to the AP restriction fills the original hull. For each pair of consecutive step-one avoider starts, let \(\ell\) be the least right endpoint at the later start, and \(p_*\) the least non-AP-restriction witness endpoint there, or \(n+1\) if none. Pair-only witnesses at the earlier start end by \(\ell\) or would miss the later avoider. Interval avoiders at the later start must end before \(p_*\), or their intersection with the witness member would restrict to a non-AP. The three contributions are bounded by \(\ell-R,\ p_*-\ell,\ n-p_*+1\), summing to \(x+1\). Starts with no avoider have at most \(x\) witnesses. The first two unpaired lists and last pair-only list cost at most \(3n\), and the extra ones at most \(n\). This yields \(qx+4n\), also when there are no avoider starts.
3. Higher-step avoiders and rooted APs reaching \(X\) with the same step share one residue and one endpoint rectangle \([1,L]\times X\). Endpoints determine the progression. The bound is \((\alpha-1)Lx+2nH\), with floor error at most \(2n/d\) at each step.
4. Distinct \(J,X\) private pairs use at most \(rx\) slots.
5. A step-one rooted interval at the same \(C,X\) endpoints as a selected witness would contain that witness's rooted triple. The two classes together use at most \(cx\) slots.
6. At step \(d\), let the largest in-\(J\) rooted right endpoint split \(J\) into first \(z=r-s\) and last \(s\) points. When there is no such AP, take \(z=0\). Let \(Y\) run from the smallest such AP left endpoint through \(c\), of size \(y\). The initial strip on \(Y\) has joint AP and witness capacity \(yz/d^2+2n/d\). In the same strip on \(C\setminus Y\), count gcd-\(d\) pairs. Two points right of \(c\) in the first strip cannot be a selected gcd-\(d\) pair, since the attaining rooted AP contains them and \(c\). Maximize the combined leading initial terms at \(y=c\), giving \(cz/d^2\). From the last strip count cross pairs to the complement in \([1,R]\setminus\{c\}\), and halve the ordered internal count. The leading sum of these is \([s(R-s)+s^2/2]/(\alpha d^2)\).

For Class 6 the first gcd rectangle has one interval per coordinate, the second at most one and two, and the internal rectangle one and one with weight \(1/2\). With multiplier \(dk\), the product error of lengths \(u,v\) with \(a,b\) components is at most \((bu+av)/(dk)+ab\). The total linear coefficients are bounded by \((c-y)+z,\ R+s,\ s\), summing to at most \(3n\). The constant floor sum is at most \(3.5m\) with \(m=\lfloor(n-1)/d\rfloor\ge1\). The sum of areas
\((c-y)z+s(R-s)+s^2/2\) is at most \(n^2/2\): the first term fits in \((R-s)^2/2\) since \(c-y+z\le R-s\). Use the same Möbius cutoff on all three terms. The tail costs at most \(n^2/(2d^2m)\le n/d\), using \(n\le2dm\). Including the first-strip endpoint error, the total is at most
\[
 (n/d)(3H_{\lfloor n/d\rfloor}+7).
\]
There is slack because \(3.5+1+2=6.5\). The function \((1+\log(n/t))/t\) decreases on \([1,n]\). Its value at 1 plus its integral is \(J_H=H^2/2+H-1/2\). This gives \(n(3J_H+7H)\). The empty initial strip uses only the last-strip count. The complete deviation including all deletions is \(n(111+12H+3J_H+e)=nM(n)\).

Add the six leading terms. The coefficient of \(Lx\) is \(\alpha\), and the remaining per-step terms have weights \(1/(\alpha d^2)\). Missing weights can be padded with nonnegative leading terms at \(s=0\). For \(L+x+r=n\) the leading loss is bounded below by \(.119Lx\) by the two-variable square completion in §9.3. Comparison with \(\binom n2\) yields \(.119 Lx\le n(M(n)+1/2)\). The original AP avoiders have steps \(1\)–\(12\). The endpoint rectangle \([1,L]\times[R,n]\) gives at most
\[
  1.565L(x+1)+3.104(L+x+1)+12 .
\]
Use \(L+x\le n\), add \(105n\) non-AP avoiders, and substitute the product-loss bound. This is exactly (32). The one-sided and straddling calculations thus give the stated mixed avoidance bound from the earlier center, private-witness and large-member estimates. The original candidate remains separate from this deduction and from the current Lean proof.
