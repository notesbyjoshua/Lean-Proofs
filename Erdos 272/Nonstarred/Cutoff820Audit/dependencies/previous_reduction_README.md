# Erdős 272 structural reduction, December 2026

This is a scalar arithmetic audit, not a standalone proof or Lean certificate.
It relies on the earlier concentrated-family theorem for n>=300, the few-avoider
lemma, and the inequalities in O'Keefe v1, especially §§4.3, 5.1, 6.1, 6.2,
10.2, 14.3–14.5, 19.4. The previous proofs and O'Keefe's computational
dependencies have not been independently reverified here.

Run:
g++ -O3 -std=c++17 two_point_check.cpp -o two_point_check
./two_point_check
python3 short_core_check.py

## Two-point transversal

Add the transversal as a pair member if absent. The concentrated-family result
excludes two pair members or more than N=n-1 pair/triple members. The
family is nonstarred. Let a<=b be exclusive minima at the two endpoints.
Both minima are >=3; a=2 would provide a second pair. The common crooked
rows and the pair contribute <=N, by the fixed-pair lemma. All genuine AP
rows of size >=3 are bounded by H(d) in (14.9). The code uses two alternatives
of (14.10) and the rate-dependent middle bound, with a=4..8. At a=3, restrict
C_x in (14.7) to crooked rows of size >=4 and restore at most N crooked
triples; the ordinary counts are unaltered. The first-contact bound is
unchanged. For a>=9 use (14.8).

For n>=1000, the uniform comparison in §14.5 for a<=8 bounds the normalized
size by .497. The a=3 correction is absorbed in N+V(3)+N <=8n, the same
8n allowance used in that comparison. For a>=9 the separate tail at
n>=2500 follows from (14.8) and (14.3); the last rational assertion checks
the comparison at 2500 using log(1250)<8. The difference increases thereafter.

Replacement: if a pair has exactly one disjoint member, remove that member
and insert the pair. A new common point would imply an original center with
at most one avoider, already excluded. A pair with zero disjoint members
is itself a transversal. Thus any counterexample has at least two omitters
per pair.

## Short core

Use s = minimum size threshold at which the intersection of short members
becomes empty, and r = first threshold with intersection size <=1. For
676<=n<1000 the previous result gives s<27*sqrt(n)/20. In any counterexample
there are no pairs due to the two-point result. Genuine stock through size
r-1 is bounded by the sum over divisors t of the common pair gap of
binom(r-t,2)-[t=1]. Add the unrestricted genuine stock at sizes >=r.
For first contacts with a smallest member of size <=r, Lemma 5.1 gives
V_0(s)+sum_{i=1}^{r-1} V_i(r-1), where
V_i(t)=t(n-i-2)-binom(t,2). This excludes small r.

If at least two triples exist they share a pair K (r>=7). Split crooked
rows into those meeting K and those missing K. The former count is at most
V_0(s)+V_1(r) by §19.4(ii). The latter share at least two labels and thus
their hull: at least two K-omitters exist, and the fixed-AP lemma gives
<=n-4 crooked K-omitters. Adding the genuine stock excludes all cases.

There is thus at most one triple and the subfamily of size >=4 has size
>=D in a counterexample (>D initially). It is nonstarred by few-avoider
lemma. For s>=36, apply §10.2 to this subfamily at the original center
with shortest omitter s. Since s<1.35sqrt(n), t=2s^2/5<n.
Use log((2n+1)/9)+1/3<23/4 for 676<=n<=999 in (10.4) and (10.5):
|H|/n^2 <= 129/800 + s/n - s^2/(2n^2) + 5n/(12s^2) + s^4/(75n^2)+7/n.
If this is strictly below (n-1)/(2n), exclude s. We retain all s<=35
without testing this formula.

Finally suppose k<r and the intersection of rows of size <=k has size
exactly two, K. Then K is the common pair of all rows of size <r.
Choose a short row and, for each label x of that row outside K, choose a
short row missing x. Every crooked row avoiding K has a first contact x
and a second contact in the corresponding trace. Each fixed pair lies
on the board of n-2 sites avoiding K, so <=n-4 crooked rows per slot.
Hence C_missing_K <= (k-2)^2(n-4). Adding the genuine stock and
V_0(s)+V_1(r) excludes K as the entire short intersection whenever
the integer arithmetic test passes. If no rows have size <=k, their
intersection is defined as the entire ground set.

The check prints thresholds for common short cores and does not
establish the global cutoff n>=820 or n>=300.
