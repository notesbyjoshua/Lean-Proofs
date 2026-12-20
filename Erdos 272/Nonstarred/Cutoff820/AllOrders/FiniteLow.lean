import Nonstarred.Cutoff820.AllOrders.FiniteResidue
import Nonstarred.Cutoff820.AllOrders.FiniteAssembly

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

variable {n k d u X v : ℕ} {F C G H : Finset (Finset ℕ)}
variable {P : Finset ℕ → Finset ℕ} {a : Finset ℕ → ℕ} {V : Finset ℕ}

/-- X bounds all block cliques, while v bounds the available label sites
on one line. The clique bound is hereditary under restriction. -/
structure FiniteSelection (n k d u X v : ℕ) (F C : Finset (Finset ℕ))
    (P : Finset ℕ → Finset ℕ) (a : Finset ℕ → ℕ) (V : Finset ℕ) : Prop where
  admiss : Admissible n F
  sub : C ⊆ crookedMembers F
  pos : 0 < d
  width : cliqueWidth d u ≤ k
  core : ∀ A ∈ C, CoreAt A (P A) d u
  large : ∀ A ∈ C, k ≤ (P A).card
  rep : ∀ A ∈ C, ∀ x, x ∈ P A ↔ ∃ i < (P A).card, x = a A+i*d
  labels : ∀ A ∈ C, A \ P A ⊆ V
  line : ∀ Q, Line Q d → (Q ∩ V).card ≤ v
  limit : ∀ y, (C.filter fun A => block y d (cliqueWidth d u) ⊆ P A).card ≤ X

def removalCap (n k d u X v b : ℕ) :=
  let t := cliqueWidth d u
  let c := (PitchPack.capacity n d-t+1)/(k-t+1)
  min (b*(c*X)) (siteLimit n k d t*X+restrictedCap n k d t u u (min X (v+u)) b)

def splitCap (n k d u X v b : ℕ) :=
  let t := cliqueWidth d u
  min (removalCap n k d u X v b)
    (max (restrictedCap n k d t u u (min X (v+u)) b)
      (removalCap n k d u X v 1 + restrictedCap n k d t u (u-1) (min X v) (b-1)))

namespace FiniteSelection
variable (B : FiniteSelection n k d u X v F C P a V)
include B

theorem clique (hg : G ⊆ C) (y : ℕ) :
    BlockClique n k d u y F (G.filter fun A => block y d (cliqueWidth d u) ⊆ P A) P a := by
  have sub : (G.filter fun A => block y d (cliqueWidth d u) ⊆ P A) ⊆ C :=
    (filter_subset _ _).trans hg
  refine ⟨B.admiss,sub.trans B.sub,fun A ha => B.core A (sub ha),fun A ha => B.large A (sub ha),
    ?_,fun _ ha => (mem_filter.mp ha).2⟩
  intro A ha
  ext x
  simp only [B.rep A (sub ha),block,mem_image,mem_range]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

theorem site (x : ℕ) :
    (C.filter fun A => x ∈ P A).card ≤ siteLimit n k d (cliqueWidth d u)*X := by
  let G := C.filter fun A => x ∈ P A
  have sub : G ⊆ C := filter_subset _ _
  have cut (A) (ha : A ∈ G) : ∃ y, block y d k ⊆ P A ∧ x ∈ block y d k := by
    obtain ⟨i,hi,he⟩ := (B.rep A (sub ha) _).mp (mem_filter.mp ha).2
    let j := min i ((P A).card-k)
    have hwidth : 2 ≤ k := (Nat.le_add_right _ _).trans B.width
    have := B.large A (sub ha)
    have h : j+k ≤ (P A).card := by unfold j; omega
    refine ⟨a A+j*d,?_,mem_image.mpr ⟨i-j,mem_range.mpr (by unfold j; omega),?_⟩⟩
    · intro z hz
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hz
      have := mem_range.mp hs
      exact (B.rep A (sub ha) _).mpr ⟨j+s,by omega,by rw [Nat.add_mul,add_assoc]⟩
    rw [add_assoc,← Nat.add_mul,Nat.add_sub_of_le (show j ≤ i from min_le_left _ _),he]
  choose! b hb hm using cut
  apply finite_site B.pos (Nat.le_add_right _ _) B.width P b hb _ hm
  · intro y
    exact (card_le_card (filter_subset_filter _ sub)).trans (B.limit y)
  · intro A ha
    exact (B.core A (sub ha)).sub.trans fun z hz =>
      mem_Icc.mpr (B.admiss.1.1.1 _ (mem_filter.mp (B.sub (sub ha))).1 z hz)

theorem bound {z j : ℕ} (hg : G ⊆ C) (R : Finset ℕ) (hr : ∀ A ∈ G, a A % d ∈ R)
    (hj : ∀ A ∈ G, ((A \ P A) ∩ G.biUnion P).card ≤ j)
    (hz : ∀ y, (G.filter fun A => block y d (cliqueWidth d u) ⊆ P A).card ≤ z) :
    G.card ≤ restrictedCap n k d (cliqueWidth d u) u j z R.card :=
  restricted_pitch B.admiss ((hg.trans B.sub).trans (filter_subset _ _)) B.pos B.width P a
    (fun A ha => B.core A (hg ha)) (fun A ha => B.large A (hg ha))
    (fun A ha => B.rep A (hg ha)) (fun _ ha => subset_biUnion_of_mem P ha) hj hz R hr

theorem ordinary (hg : G ⊆ C) (R : Finset ℕ) (hr : ∀ A ∈ G, a A % d ∈ R)
    {z : ℕ} (hz : ∀ y, (G.filter fun A => block y d (cliqueWidth d u) ⊆ P A).card ≤ z) :
    G.card ≤ restrictedCap n k d (cliqueWidth d u) u u z R.card :=
  B.bound hg R hr (fun A ha => (card_le_card inter_subset_left).trans (B.core A (hg ha)).loss) hz

theorem removal (hg : G ⊆ C) (R : Finset ℕ) (hr : ∀ A ∈ G, a A % d ∈ R) :
    G.card ≤ removalCap n k d u X v R.card := by
  unfold removalCap
  apply le_min
  · have h := B.ordinary hg R hr (z := X)
      (fun y => (card_le_card (filter_subset_filter _ hg)).trans (B.limit y))
    exact h.trans (min_le_left _ _)
  obtain ⟨x,hx⟩ := finite_pivot (n := n) (k := k) (F := F) (u := u) P a B.labels B.line
  let H := G.filter fun A => ¬ x ∈ P A
  have sub : H ⊆ G := filter_subset _ _
  have cap (y) : (H.filter fun A => block y d (cliqueWidth d u) ⊆ P A).card ≤ min X (v+u) := by
    refine le_min ((card_le_card (filter_subset_filter _ (sub.trans hg))).trans (B.limit y)) ?_
    apply le_of_not_gt
    intro he
    have hit := hx _ ((filter_subset _ _).trans (sub.trans hg)) y (B.clique (sub.trans hg) y) he
    obtain ⟨A,ha,hm⟩ := mem_biUnion.mp hit
    exact (mem_filter.mp (mem_filter.mp ha).1).2 hm
  have h := B.ordinary (sub.trans hg) R (fun A ha => hr A (sub ha)) cap
  rw [← filter_card_add_filter_neg_card_eq_card (s := G) (fun A => x ∈ P A)]
  exact Nat.add_le_add ((card_le_card (filter_subset_filter _ hg)).trans (B.site x)) h

theorem residue (A) (ha : A ∈ C) (x) (hx : x ∈ P A) : x % d = a A % d := by
  obtain ⟨i,_,rfl⟩ := (B.rep A ha x).mp hx
  simp

/-- If a heavy block exists, isolate its residue. Every owner on another
line has to spend a label in the isolated line. -/
theorem split_lines (R : Finset ℕ) (hr : ∀ A ∈ C, a A % d ∈ R) :
    C.card ≤ splitCap n k d u X v R.card := by
  unfold splitCap
  refine le_min (B.removal (Subset.refl _) R hr) ?_
  by_cases h : ∀ y, (C.filter fun A => block y d (cliqueWidth d u) ⊆ P A).card ≤ v+u
  · exact (B.ordinary (Subset.refl _) R hr (fun y => le_min (B.limit y) (h y))).trans
      (le_max_left _ _)
  push_neg at h
  obtain ⟨y,hy⟩ := h
  let G := C.filter fun A => block y d (cliqueWidth d u) ⊆ P A
  have hg : G ⊆ C := filter_subset _ _
  have Q : BlockClique n k d u y F G P a := B.clique (Subset.refl _) y
  have heavy : v+u < G.card := hy
  let r := y % d
  have root (A) (ha : A ∈ G) : y ∈ P A :=
    Q.shared A ha (mem_image.mpr ⟨0,mem_range.mpr (by
      have : 2 ≤ cliqueWidth d u := Nat.le_add_right _ _
      omega),by simp⟩)
  have hR : r ∈ R := by
    obtain ⟨A,ha⟩ := card_pos.mp (by omega : 0 < G.card)
    unfold r
    rw [B.residue A (hg ha) y (root A ha)]
    exact hr A (hg ha)
  let H := C.filter fun A => ¬ a A % d = r
  have hh : H ⊆ C := filter_subset _ _
  have dis : Disjoint (G.biUnion P) (H.biUnion P) := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨A,ha,hx⟩ := mem_biUnion.mp hx
    obtain ⟨D,hd,hx'⟩ := mem_biUnion.mp hx'
    apply (mem_filter.mp hd).2
    exact (B.residue D (hh hd) x hx').symm.trans ((B.residue A (hg ha) x hx).trans
      (B.residue A (hg ha) y (root A ha)).symm)
  have label (A) (ha : A ∈ H) : ((A \ P A) ∩ H.biUnion P).card ≤ u-1 := by
    obtain ⟨x,hx⟩ := Q.heavy_contact (fun D hd => B.labels D (hg hd)) B.line heavy
      (mem_filter.mp (B.sub (hh ha))).1 (B.core A (hh ha))
    obtain ⟨hx,hm⟩ := mem_inter.mp hx
    have hno := disjoint_left.mp dis hx
    have he : x ∈ A \ P A := mem_sdiff.mpr ⟨hm,fun he => hno (mem_biUnion.mpr ⟨A,ha,he⟩)⟩
    have sub : (A \ P A) ∩ H.biUnion P ⊆ (A \ P A).erase x := by
      intro z hz
      obtain ⟨hz,ht⟩ := mem_inter.mp hz
      exact mem_erase.mpr ⟨fun e => hno (e ▸ ht),hz⟩
    have := card_le_card sub
    have := card_erase_add_one he
    have := (B.core A (hh ha)).loss
    omega
  have cap (s) : (H.filter fun A => block s d (cliqueWidth d u) ⊆ P A).card ≤ min X v := by
    refine le_min ((card_le_card (filter_subset_filter _ hh)).trans (B.limit s)) ?_
    have sub : (H.filter fun A => block s d (cliqueWidth d u) ⊆ P A).biUnion P ⊆ H.biUnion P := by
      intro x hx
      obtain ⟨A,ha,hx⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨A,(mem_filter.mp ha).1,hx⟩
    exact (Q.external_charge (B.clique hh s) (fun A ha => B.labels A (hg ha))
      (fun A ha => B.labels A (hh (mem_filter.mp ha).1)) B.line heavy (dis.mono_right sub)).1
  have other := B.bound hh (R.erase r)
    (fun A ha => mem_erase.mpr ⟨(mem_filter.mp ha).2,hr A (hh ha)⟩) label cap
  rw [card_erase_of_mem hR] at other
  have one := B.removal (G := C.filter fun A => a A % d = r) (filter_subset _ _) {r}
    (fun _ ha => mem_singleton.mpr (mem_filter.mp ha).2)
  rw [card_singleton] at one
  apply le_trans _ (le_max_right _ _)
  rw [← filter_card_add_filter_neg_card_eq_card (s := C) (fun A => a A % d = r)]
  exact Nat.add_le_add one other

#print axioms clique
#print axioms site
#print axioms bound
#print axioms removal
#print axioms split_lines
end FiniteSelection
end Erdos272.Nonstarred.Cutoff820.AllOrders


namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

/-- A check at N-1 suffices. The choice N=0 is always valid. -/
def UnionTest (n m L p N : ℕ) : Prop :=
  N = 0 ∨ stockValue n m + stockValue (N-1) L < p + stockValue n L

def cutPrice (n k d t L p j : ℕ) :=
  let w := (t-1)*d
  let rp := (k-t)*d+1
  if 2*t ≤ k+1 ∧ 0 < p then
    if stockValue (n-rp) L < p then cutCap n p w
    else if w*(n-rp)+triangleSum j < p then cutCap n p w + (n-rp-w-j) else n
  else n

def exteriorLength (n m k d t : ℕ) := max (max m (t*d)) (n-(k-t)*d)
def pitchCharge (n m k d u p N j : ℕ) :=
  let t := cliqueWidth d u
  let L := max m (t*d)
  let q := p+stockValue n L-stockValue n m
  let X := min (n-N) (cutPrice n k d t L q j)
  splitCap n k d u X (lineCap n (n-N) d) (min d (n-(k-1)*d))

variable {n m k d u p N j t L y : ℕ} {F C : Finset (Finset ℕ)}
variable {P : Finset ℕ → Finset ℕ} {a : Finset ℕ → ℕ}

theorem BlockClique.certified_cut (B : BlockClique n k d u y F C P a)
    (ht : t = cliqueWidth d u) (hd : 0 < d) (hm : 1 ≤ L) (hl : t*d ≤ L)
    (hp : p ≤ (longOrdinary F L).card) (j : ℕ) :
    C.card ≤ cutPrice n k d t L p j := by
  have hs : longOrdinary F L ⊆ ordinaryRows F := filter_subset _ _
  have len : ∀ I ∈ longOrdinary F L, L ≤ I.card := fun _ h => (mem_filter.mp h).2
  have board : C.card ≤ n :=
    (finite_clique B.admiss B.sub P B.core B.shared).trans (Nat.sub_le _ _)
  simp only [cutPrice]
  split
  case isFalse => exact board
  next h =>
    split
    next he =>
      rw [← stock_eval _ _ hm] at he
      exact B.cut_price ht rfl h.1 hd hs len hl hp he
    split
    · next he => exact B.far_price ht rfl h.1 hd hs (fun I hi => hl.trans (len I hi)) hp rfl he
    exact board

theorem residues_of_starts (hd : 0 < d) (h : ∀ A ∈ C, 1 ≤ a A ∧ a A ≤ n) :
    ∃ R : Finset ℕ, R.card = min d n ∧ ∀ A ∈ C, a A % d ∈ R := by
  rcases le_or_gt d n with e|e
  · exact ⟨range d,by rw [card_range,min_eq_left e],fun _ _ => mem_range.mpr (Nat.mod_lt _ hd)⟩
  refine ⟨Icc 1 n,by rw [Nat.card_Icc,Nat.add_sub_cancel,min_eq_right e.le],?_⟩
  intro A ha
  rw [Nat.mod_eq_of_lt ((h A ha).2.trans_lt e)]
  exact mem_Icc.mpr (h A ha)

set_option maxHeartbeats 1000000 in
theorem pitch_charge (hF : Admissible n F) (hc : C ⊆ crookedMembers F)
    (hm : 1 ≤ m) (hd : 0 < d) (ht : cliqueWidth d u ≤ k)
    (hp : p ≤ (longOrdinary F m).card)
    (P : Finset ℕ → Finset ℕ) (a : Finset ℕ → ℕ)
    (hg : ∀ A ∈ C, CoreAt A (P A) d u)
    (hk : ∀ A ∈ C, k ≤ (P A).card)
    (hr : ∀ A ∈ C, ∀ x, x ∈ P A ↔ ∃ i < (P A).card, x = a A+i*d)
    (hN : UnionTest n m (exteriorLength n m k d (cliqueWidth d u)) p N) (j : ℕ) :
    C.card ≤ pitchCharge n m k d u p N j := by
  let t := cliqueWidth d u
  let L := max m (t*d)
  let M := exteriorLength n m k d t
  let V := Icc 1 n \ (longOrdinary F M).biUnion id
  let q := p+stockValue n L-stockValue n m
  let X := min (n-N) (cutPrice n k d t L q j)
  have h₂ : 2 ≤ t := Nat.le_add_right _ _
  have tk : t ≤ k := ht
  have ml : m ≤ L := le_max_left _ _
  have tl : t*d ≤ L := le_max_right _ _
  have lm : L ≤ M := le_max_left _ _
  have tm := tl.trans lm
  have hm' := ml.trans lm
  have span : n ≤ M+(k-t)*d := by
    have : n-(k-t)*d ≤ M := le_max_right _ _
    omega
  have hf : C ⊆ F := hc.trans (filter_subset _ _)
  have start (A) (ha : A ∈ C) : block (a A) d k ⊆ P A := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (hr A ha _).mpr ⟨i,(mem_range.mp hi).trans_le (hk A ha),rfl⟩
  have board (A) (ha : A ∈ C) (x) (hx : x ∈ block (a A) d k) :=
    hF.1.1.1 _ (hf ha) x ((hg A ha).sub (start A ha hx))
  obtain ⟨R,hcard,hR⟩ := residues_of_starts (n := n-(k-1)*d) (C := C) (a := a) hd (by
    intro A ha
    have hlo := (board A ha _ (mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩)).1
    have hhi := (board A ha _ (mem_image.mpr ⟨k-1,mem_range.mpr (by omega),rfl⟩)).2
    simp only [zero_mul,add_zero] at hlo
    omega)
  have hq : q ≤ (longOrdinary F L).card := by
    unfold q
    rw [← stock_eval _ _ (hm.trans ml),← stock_eval _ _ hm]
    have := length_transfer hF ml
    omega
  have hB : FiniteSelection n k d u X (lineCap n (n-N) d) F C P a V := by
    refine ⟨hF,hc,hd,ht,hg,hk,hr,?_,?_,?_⟩
    · intro A ha x hx
      refine mem_sdiff.mpr ⟨mem_Icc.mpr (hF.1.1.1 _ (hf ha) _ (mem_sdiff.mp hx).1),?_⟩
      intro he
      obtain ⟨I,hi,he⟩ := mem_biUnion.mp he
      obtain ⟨hi,hsize⟩ := mem_filter.mp hi
      have hne : A ≠ I := fun e => (mem_filter.mp (hc ha)).2 (e.symm ▸ interval_ap hF hi)
      obtain ⟨hi,l,r,rfl⟩ := mem_filter.mp hi
      change x ∈ Icc l r at he
      have hl := (hF.1.1.1 _ hi l (mem_Icc.mpr ⟨le_rfl,by have := mem_Icc.mp he; omega⟩)).1
      have hhi := (hF.1.1.1 _ hi r (mem_Icc.mpr ⟨by have := mem_Icc.mp he; omega,le_rfl⟩)).2
      exact disjoint_left.mp ((hg A ha).exterior hF (hf ha) hi ht (start A ha) hl hhi
        (tm.trans hsize) (span.trans (Nat.add_le_add_right hsize _)) hne) hx he
    · intro Q hQ
      exact exterior_line hF hm hm' hp hN hd
        (fun x hx => (mem_sdiff.mp (mem_inter.mp hx).2).1)
        (fun x hx y hy => (hQ _ (mem_inter.mp hx).1 _ (mem_inter.mp hy).1).residue)
        (disjoint_left.mpr (fun _ hx => (mem_sdiff.mp (mem_inter.mp hx).2).2))
    · intro y
      let G := C.filter fun A => block y d t ⊆ P A
      have sub : G ⊆ C := filter_subset _ _
      have B : BlockClique n k d u y F G P a := by
        refine ⟨hF,sub.trans hc,fun A ha => hg A (sub ha),fun A ha => hk A (sub ha),?_,
          fun _ ha => (mem_filter.mp ha).2⟩
        intro A ha
        ext x
        simp only [hr A (sub ha),block,mem_image,mem_range]
        exact exists_congr fun _ => and_congr_right fun _ => eq_comm
      refine le_min ?_ (B.certified_cut rfl hd (hm.trans ml) tl hq j)
      have h₁ := transfer_union hF hm hm' hp hN
      have h₂ := B.exterior_cap ht tm span (S := longOrdinary F M)
        (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
      change G.card ≤ n-N
      omega
  have result := hB.split_lines R hR
  rw [hcard] at result
  exact result

theorem width_bound (d u : ℕ) : cliqueWidth d u ≤ u+2 := by
  rw [cliqueWidth,add_comm u 2]
  apply Nat.add_le_add_left
  exact Finset.sup_le_iff.mpr (fun _ _ => Nat.div_le_self _ _)

/-- Both numerical witnesses may be supplied by untrusted searches.
Only the predecessor check is needed for N. The cut tests check j
internally and revert to the trivial bound if it is too large. -/
theorem finite_low {E : Finset (Finset ℕ)} (hF : Admissible n F)
    (hm : 2*u+2 ≤ m) (hs : ∀ A ∈ crookedMembers F, A ∉ E → m ≤ A.card)
    (hp : p ≤ (longOrdinary F m).card) (N J : ℕ → ℕ)
    (hN : ∀ d ∈ Icc 1 ((n-1)/(m-u-1)),
      UnionTest n m (exteriorLength n m (m-u) d (cliqueWidth d u)) p (N d)) :
    lowCount F E u ≤ ∑ d ∈ Icc 1 ((n-1)/(m-u-1)), pitchCharge n m (m-u) d u p (N d) (J d) := by
  let C := (crookedMembers F \ E).filter fun A => deficit A ≤ u
  have hc : C ⊆ crookedMembers F := (filter_subset _ _).trans sdiff_subset
  have hf : C ⊆ F := hc.trans (filter_subset _ _)
  let D := Icc 1 ((n-1)/(m-u-1))
  have info (A) : ∃ P d a, A ∈ C → CoreAt A P d u ∧ m-u ≤ P.card ∧ d ∈ D ∧
      ∀ x, x ∈ P ↔ ∃ i < P.card, x = a+i*d := by
    by_cases ha : A ∈ C
    · obtain ⟨B⟩ := layout_of_deficit (nonempty_iff_ne_empty.mpr (hF.1.2 A (hf ha)))
        (mem_filter.mp ha).2
      have hl := B.isCore.loss
      rw [card_sdiff B.isCore.sub] at hl
      have := hs A (hc ha) (mem_sdiff.mp (mem_filter.mp ha).1).2
      have hlen : m-u ≤ B.core.card := by omega
      have lo := (hF.1.1.1 _ (hf ha) _ (B.isCore.sub ((B.rep _).mpr ⟨0,by omega,rfl⟩))).1
      simp only [zero_mul,add_zero] at lo
      have hi := (hF.1.1.1 _ (hf ha) _ (B.isCore.sub ((B.rep _).mpr ⟨m-u-1,by omega,rfl⟩))).2
      exact ⟨B.core,B.pitch,B.start,fun _ => ⟨B.isCore,hlen,mem_Icc.mpr ⟨B.isCore.pos,
        (Nat.le_div_iff_mul_le (by omega : 0 < m-u-1)).mpr (by rw [mul_comm]; omega)⟩,B.rep⟩⟩
    exact ⟨∅,0,0,fun e => (ha e).elim⟩
  choose P d a g using info
  let S := fun t => C.filter fun A => d A = t
  have sub : C ⊆ D.biUnion S := fun A ha =>
    mem_biUnion.mpr ⟨_,(g A ha).2.2.1,mem_filter.mpr ⟨ha,rfl⟩⟩
  change C.card ≤ _
  refine ((card_le_card sub).trans card_biUnion_le).trans (sum_le_sum ?_)
  intro t ht
  have inc : S t ⊆ C := filter_subset _ _
  have hw := width_bound t u
  refine pitch_charge hF (inc.trans hc) (by omega) (mem_Icc.mp ht).1 (by omega) hp P a
    ?_ (fun A ha => (g A (inc ha)).2.1) ?_ (hN t ht) (J t)
  · intro A ha
    rw [← (mem_filter.mp ha).2]
    exact (g A (inc ha)).1
  · intro A ha
    rw [← (mem_filter.mp ha).2]
    exact (g A (inc ha)).2.2.2

#print axioms BlockClique.certified_cut
#print axioms residues_of_starts
#print axioms pitch_charge
#print axioms width_bound
#print axioms finite_low
end Erdos272.Nonstarred.Cutoff820.AllOrders
