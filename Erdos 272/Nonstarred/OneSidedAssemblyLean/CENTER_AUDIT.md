# Center selection audit

## Large members (22)

Take $h=\lfloor t/5\rfloor$. The weighted-gap estimate for members with at least $h+1$ points outside a longest AP gives $2n^3/(t^2(h+1))\le10n^3/t^3$. For the other members use the disjoint bands $(5^jt,5^{j+1}t]$. With $s=5^jt$ and $L=s-2h$, the checked per-step estimate uses the core cap $\min(5s,n/d+1)$. Since $t\ge50$, we have $3h+2\le s$ in every band.

For $m\le X$ and $X\ge M/C>0$, Lean checks
$$
\sum_{d=1}^m\min(C,M/d)\le M(1+\log(XC/M)).
$$
A comparison with the continuous primitive of $\min(C,M/x)$ handles the step that crosses $M/C$. Apply this with $X=n/L$. The first term of (20) uses $M=n^2/L$, $C=4n$. For the second, $\min(5s,n/d+1)\le\min(5s,n/d)+1$ gives the cap $5s$ and an extra $n/L$ before multiplying by $2n/L$. This gives the checked estimate (21).

After multiplying the band bound by $s/n^2$, the first band has $L/s\ge0.6$ and $h/s\le0.2$. Later bands have $L/s\ge0.92$ and $h/s\le0.04$. The coefficient decreases as $L/s$ increases throughout the range $0.6\le L/s\le1$. The later band weights relative to the first sum to $\sum_{j\ge1}5^{-j}=1/4$. The coefficient can be bounded rationally using $\log 4<1.387$, $\log(25/3)<2.121$, and $\log(125/23)<1.694$. Each of these three log bounds follows by placing the indicated rational logarithm bound in the exponential series and retaining terms through degree 20. The resulting rational bound for the total coefficient is below 17.2. Lean verifies the partition, both rational band bounds, and the finite geometric sum in CenterLarge.lean. Its theorem center_large_member_bound proves (22) for actual admissible families.

## Small members (25)

The hitting theorem against a fixed avoider leaves out only members that have no hitting triple. The short-family proof requires a larger filter. For each selected center $c$, remove all members that own any exceptional private triple of either catalogue shape at $c$. The Lean declaration bounded_all_exceptional_owners checks the same bound for this larger removal because a slot still has at most one owner. This lets the argument rule out an exceptional triple even for a member that already has some hitting triple.

For a survivor and a chosen anchor $b>c$, the divisor family of runs between $c$ and $b$ is gcd-closed. If the missing divisor in the prime obstruction is $g$ and $c+g$ is present, use the divisible triple $\{c,c+g,b\}$. If $c+g$ is absent, use the prime pair $\{c+gp,c+gq\}$. Either case would give an exceptional triple. Write $d$ for the minimum divisor and take the maximal contiguous step-$d$ run through the two anchors. Every member point on the $d$-lattice belongs to this run. A lattice point outside it would make a defective divisible triple with $c,c+d$, since the hull of these three points would extend the run. Every point off the lattice supplies a defective triple with $c,b$, since a complete hull would put $\gcd(b-c,|x-c|)$ in the run family. Reflection handles anchors left of $c$.

In the shallow case, the run has at least $2h+3$ points and the member has at most $h$ outside points. A competing AP meeting the run with step divisible by $d$ stays in the same residue class and lies in the run. With any other step, two consecutive points of the competing AP cannot both lie in the run. Send each point in the run to its successor in that AP, with a possible exception at its last point. The map is injective and lands outside the run, so the competing AP has at most $2h+1$ points. An AP disjoint from the run has at most $h$ points. Thus the run is a longest AP.

At a fixed step and residue, choose the core with earliest right endpoint $x$. Every core meeting the chosen core contains $x$, so there are at most $2n$ such cores by depth. Each other member meets the chosen member, and any point of their intersection must be outside both cores. The two cores are disjoint on the same lattice and every outside point is off that lattice. There are at most $h$ choices in the chosen member's outside set, each with within-residue multiplicity at most $n/(Ld)$. This gives the extra $hn/(Ld)$ in the manuscript's residue cap. Lean verifies the earliest-endpoint estimate in CenterResidue.lean, the anchored private charge in CenterShortCharges.lean, and the shallow count from selected cores in CenterShortShallow.lean. CenterAnchorDivisors.lean constructs the core and its private witnesses for a right anchor. CenterLatticeLongest.lean checks the successor injection. CenterAnchor.lean handles reflection and proves (25) and center selection for the stated tail.

## Uniform margins

The Lean proof uses \(x=(n/1{,}220{,}000)^{1/21}\), \(v=\lceil609x^7
ceil\), \(t=\lceil1948x^9
ceil\), and \(m_0=165.5x^{14}\). These are slightly different choices from the manuscript. They make the powers in all uniform estimates integral. The lower density used in the comparison is \(0.08873\), the fraction of short members forced by (22) is greater than \(0.0782\), and (25) bounds that fraction by \(0.075\) in the branch with no long-avoider center. The log estimates follow from the finite exponential series at the base and \(\log x\le x-1\) on \(x\ge1\). The comparison of \(me_t/n+10.15/m\) over the allowed interval uses the secant inequality for the reciprocal and checks the two endpoints.
