import Nonstarred.Cutoff820.CrossContactGeometry.Bounds

namespace Erdos272.Nonstarred.Cutoff820

open Finset

def crossHullTest (u v x y : ℕ) : Prop :=
  min u (min x y) ≤ v ∧ v ≤ max u (max x y) ∧
    (offsetMagnitude u x).gcd (offsetMagnitude u y) ∣ offsetMagnitude u v

instance (u v x y : ℕ) : Decidable (crossHullTest u v x y) := by
  unfold crossHullTest
  infer_instance

def crossContactsMissingHull (u v : ℕ) (L R : Finset ℕ) : Finset (ℕ × ℕ) :=
  (L ×ˢ R).filter (fun p => ¬crossHullTest u v p.1 p.2)

def sitesBeforeAbsentAnchor (u v : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun x => (u < v ∧ x < v) ∨ (v < u ∧ v < x))

def crossOffsetMultiples (u d : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun x => d ∣ offsetMagnitude u x)

private theorem crossContactGap_eq_magnitude (u v : ℕ) :
    crossContactGap u v = offsetMagnitude u v := by
  rcases le_total u v with h | h
  · rw [crossContactGap,max_eq_right h,min_eq_left h,right_offset h]
  · rw [crossContactGap,max_eq_left h,min_eq_right h,left_offset h]

/-- Both the span and the residue are enough to force the absent anchor,
regardless of the order of the two contacts and the root. -/
theorem ap_forces_anchor_of_crossHullTest {u v x y : ℕ} (hv : crossHullTest u v x y) :
    APForcesAnchor u v x y := by
  intro P hP hu hx hy
  obtain ⟨a,d,k,hd,hk,hrep⟩ := hP
  have hdata z (hz : z ∈ P) : a ≤ z ∧ z ≤ a+(k-1)*d ∧ a ≡ z [MOD d] := by
    obtain ⟨i,hi,he⟩ := (hrep z).mp hz
    have hlow : a ≤ z := by omega
    have hhigh := Nat.mul_le_mul_right d (show i ≤ k-1 by omega)
    exact ⟨hlow,by omega,(Nat.modEq_iff_dvd' hlow).2
      (by rw [he,Nat.add_sub_cancel_left]; exact dvd_mul_left d i)⟩
  obtain ⟨hau,hub,huM⟩ := hdata u hu
  obtain ⟨hax,hxb,hxM⟩ := hdata x hx
  obtain ⟨hay,hyb,hyM⟩ := hdata y hy
  have hav : a ≤ v := (le_min hau (le_min hax hay)).trans hv.1
  have hvb : v ≤ a+(k-1)*d := hv.2.1.trans (max_le hub (max_le hxb hyb))
  have hdx := offset_dvd_iff_modEq.mpr (hxM.symm.trans huM)
  have hdy := offset_dvd_iff_modEq.mpr (hyM.symm.trans huM)
  have hdv := (Nat.dvd_gcd hdx hdy).trans hv.2.2
  have hvM := offset_dvd_iff_modEq.mp hdv
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' hav).mp (huM.trans hvM.symm)
  have hj' : v = a+j*d := by rw [Nat.mul_comm] at hj; omega
  have hle : j*d ≤ (k-1)*d := by omega
  have hjk := (Nat.le_of_mul_le_mul_right hle hd)
  exact (hrep v).mpr ⟨j,by omega,hj'⟩

/-- Inclusion-minimal divisibility obstructions suffice to detect every bad gcd. -/
def minimalCrossDivisors (l r g : ℕ) : Finset ℕ :=
  (crossDivisors l r g).filter (fun d =>
    ∀ e ∈ crossDivisors l r g, e ∣ d → d ≤ e)

private theorem minimal_cross_divisor_dvd {l r g k : ℕ}
    (hk : k ∈ crossDivisors l r g) :
    ∃ d ∈ minimalCrossDivisors l r g, d ∣ k := by
  let S := (crossDivisors l r g).filter (fun e => e ∣ k)
  have hS : S.Nonempty := ⟨k,mem_filter.mpr ⟨hk,dvd_rfl⟩⟩
  obtain ⟨hd,hdk⟩ := mem_filter.mp (min'_mem S hS)
  refine ⟨S.min' hS,mem_filter.mpr ⟨hd,?_⟩,hdk⟩
  intro e he hed
  exact min'_le S e (mem_filter.mpr ⟨he,hed.trans hdk⟩)

private theorem bad_unoriented_contact_class {L R : Finset ℕ} {l r u v : ℕ}
    (hl : ∀ x ∈ L, x ≠ u ∧ offsetMagnitude u x ≤ l)
    (hr : ∀ y ∈ R, y ≠ u ∧ offsetMagnitude u y ≤ r)
    {p : ℕ × ℕ} (hp : p ∈ crossContactsMissingHull u v L R) :
    p ∈ sitesBeforeAbsentAnchor u v L ×ˢ sitesBeforeAbsentAnchor u v R ∨
      ∃ d ∈ minimalCrossDivisors l r (crossContactGap u v),
        p ∈ crossOffsetMultiples u d L ×ˢ crossOffsetMultiples u d R := by
  obtain ⟨hpLR,hbad⟩ := mem_filter.mp hp
  obtain ⟨hx,hy⟩ := mem_product.mp hpLR
  have hbad' : ¬ (min u (min p.1 p.2) ≤ v ∧ v ≤ max u (max p.1 p.2) ∧
      (offsetMagnitude u p.1).gcd (offsetMagnitude u p.2) ∣ offsetMagnitude u v) := hbad
  by_cases h₁ : min u (min p.1 p.2) ≤ v
  · by_cases h₂ : v ≤ max u (max p.1 p.2)
    · right
      let d := (offsetMagnitude u p.1).gcd (offsetMagnitude u p.2)
      have hdnot : ¬ d ∣ crossContactGap u v := by
        rw [crossContactGap_eq_magnitude]
        exact fun h => hbad' ⟨h₁,h₂,h⟩
      have hdx : d ∣ offsetMagnitude u p.1 := Nat.gcd_dvd_left _ _
      have hdy : d ∣ offsetMagnitude u p.2 := Nat.gcd_dvd_right _ _
      have hxpos : 0 < offsetMagnitude u p.1 := by
        have := (hl _ hx).1
        unfold offsetMagnitude
        omega
      have hypos : 0 < offsetMagnitude u p.2 := by
        have := (hr _ hy).1
        unfold offsetMagnitude
        omega
      have hd2 : 2 ≤ d := by
        have hdpos := Nat.pos_of_dvd_of_pos hdx hxpos
        by_contra! h
        have he : d=1 := by omega
        exact hdnot (by simp [he])
      have hd : d ∈ crossDivisors l r (crossContactGap u v) :=
        mem_filter.mpr ⟨mem_Icc.mpr ⟨hd2,le_min
          ((Nat.le_of_dvd hxpos hdx).trans (hl _ hx).2)
          ((Nat.le_of_dvd hypos hdy).trans (hr _ hy).2)⟩,hdnot⟩
      obtain ⟨e,he,hed⟩ := minimal_cross_divisor_dvd hd
      exact ⟨e,he,mem_product.mpr
        ⟨mem_filter.mpr ⟨hx,hed.trans hdx⟩,mem_filter.mpr ⟨hy,hed.trans hdy⟩⟩⟩
    · left
      have hmax : max u (max p.1 p.2) < v := lt_of_not_ge h₂
      have huv : u < v := (le_max_left _ _).trans_lt hmax
      have hxv : p.1 < v := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hmax
      have hyv : p.2 < v := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hmax
      exact mem_product.mpr
        ⟨mem_filter.mpr ⟨hx,Or.inl ⟨huv,hxv⟩⟩,mem_filter.mpr ⟨hy,Or.inl ⟨huv,hyv⟩⟩⟩
  · left
    have hmin : v < min u (min p.1 p.2) := lt_of_not_ge h₁
    have hvu : v < u := hmin.trans_le (min_le_left _ _)
    have hvx : v < p.1 := hmin.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hvy : v < p.2 := hmin.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    exact mem_product.mpr
      ⟨mem_filter.mpr ⟨hx,Or.inr ⟨hvu,hvx⟩⟩,mem_filter.mpr ⟨hy,Or.inr ⟨hvu,hvy⟩⟩⟩

def crossHullCoverBudget (u v l r : ℕ) (L R : Finset ℕ) : ℕ :=
  min (sitesBeforeAbsentAnchor u v L).card (sitesBeforeAbsentAnchor u v R).card +
    ∑ d ∈ minimalCrossDivisors l r (crossContactGap u v),
      min (crossOffsetMultiples u d L).card (crossOffsetMultiples u d R).card

private def smallerSide (L R : Finset ℕ) : Finset ℕ :=
  if L.card ≤ R.card then L else R

private theorem smallerSide_subset (L R : Finset ℕ) : smallerSide L R ⊆ L ∪ R := by
  unfold smallerSide
  split
  · exact subset_union_left
  · exact subset_union_right

private theorem smallerSide_card (L R : Finset ℕ) :
    (smallerSide L R).card = min L.card R.card := by
  unfold smallerSide
  split
  · exact (min_eq_left ‹_›).symm
  · exact (min_eq_right (le_of_not_ge ‹_›)).symm

private theorem smallerSide_hits {L R : Finset ℕ} {p : ℕ × ℕ} (hp : p ∈ L ×ˢ R) :
    p.1 ∈ smallerSide L R ∨ p.2 ∈ smallerSide L R := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp hp
  unfold smallerSide
  split
  · exact Or.inl h₁
  · exact Or.inr h₂

/-- The span failure rectangle and the exceptional divisor rectangles give
a contact cover without a left-right orientation assumption. -/
theorem unoriented_cross_contacts_vertex_cover {L R : Finset ℕ} {l r u v : ℕ}
    (hl : ∀ x ∈ L, x ≠ u ∧ offsetMagnitude u x ≤ l)
    (hr : ∀ y ∈ R, y ≠ u ∧ offsetMagnitude u y ≤ r) :
    ∃ H ⊆ L ∪ R, H.card ≤ crossHullCoverBudget u v l r L R ∧
      ∀ p ∈ L ×ˢ R, p.1 ∈ H ∨ p.2 ∈ H ∨ crossHullTest u v p.1 p.2 := by
  let A := smallerSide (sitesBeforeAbsentAnchor u v L) (sitesBeforeAbsentAnchor u v R)
  let D := minimalCrossDivisors l r (crossContactGap u v)
  let B := fun d => smallerSide (crossOffsetMultiples u d L) (crossOffsetMultiples u d R)
  have hA : A ⊆ L ∪ R := (smallerSide_subset _ _).trans
    (union_subset ((filter_subset _ _).trans subset_union_left)
      ((filter_subset _ _).trans subset_union_right))
  have hB : D.biUnion B ⊆ L ∪ R := by
    intro z hz
    obtain ⟨d,_,hd⟩ := mem_biUnion.mp hz
    exact (smallerSide_subset _ _).trans
      (union_subset ((filter_subset _ _).trans subset_union_left)
        ((filter_subset _ _).trans subset_union_right)) hd
  refine ⟨A ∪ D.biUnion B,union_subset hA hB,?_ ,?_⟩
  · refine (card_union_le _ _).trans (Nat.add_le_add ?_ (card_biUnion_le.trans (sum_le_sum ?_)))
    · exact (smallerSide_card _ _).le
    · exact fun d _ => (smallerSide_card _ _).le
  · intro p hp
    by_cases h : crossHullTest u v p.1 p.2
    · exact Or.inr (Or.inr h)
    rcases bad_unoriented_contact_class hl hr (mem_filter.mpr ⟨hp,h⟩) with h | h
    · rcases smallerSide_hits h with hx | hy
      · exact Or.inl (mem_union_left _ hx)
      · exact Or.inr (Or.inl (mem_union_left _ hy))
    · obtain ⟨d,hd,hp'⟩ := h
      rcases smallerSide_hits hp' with hx | hy
      · exact Or.inl (mem_union_right _ (mem_biUnion.mpr ⟨d,hd,hx⟩))
      · exact Or.inr (Or.inl (mem_union_right _ (mem_biUnion.mpr ⟨d,hd,hy⟩)))

/-- An explicit upper bound for every cross contact that fails the hull test. -/
theorem unoriented_cross_contacts_missing_hull_count {L R : Finset ℕ} {l r u v : ℕ}
    (hl : ∀ x ∈ L, x ≠ u ∧ offsetMagnitude u x ≤ l)
    (hr : ∀ y ∈ R, y ≠ u ∧ offsetMagnitude u y ≤ r) :
    (crossContactsMissingHull u v L R).card ≤
      (sitesBeforeAbsentAnchor u v L).card*(sitesBeforeAbsentAnchor u v R).card +
      ∑ d ∈ minimalCrossDivisors l r (crossContactGap u v),
        (crossOffsetMultiples u d L).card*(crossOffsetMultiples u d R).card := by
  let A := sitesBeforeAbsentAnchor u v L ×ˢ sitesBeforeAbsentAnchor u v R
  let S := fun d => crossOffsetMultiples u d L ×ˢ crossOffsetMultiples u d R
  let D := minimalCrossDivisors l r (crossContactGap u v)
  have hs : crossContactsMissingHull u v L R ⊆ A ∪ D.biUnion S := by
    intro p hp
    rcases bad_unoriented_contact_class hl hr hp with h | h
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_biUnion.mpr h)
  refine (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add ?_ (card_biUnion_le.trans (sum_le_sum ?_))))
  · exact (card_product _ _).le
  · exact fun d _ => (card_product _ _).le

def omitterHullBudget (n u v : ℕ) (B D : Finset ℕ) : ℕ :=
  ((B ∩ D).erase v).card + crossHullCoverBudget u v n n (B \ D) (D \ B)

private theorem omitter_hull_catalogues {n u v : ℕ} {B D : Finset ℕ}
    (hu : u ∈ Icc 1 n) (hB : B ⊆ Icc 1 n) (hD : D ⊆ Icc 1 n)
    (huB : u ∉ B) (huD : u ∉ D) :
    ∃ H ⊆ B ∪ D, ∃ Q : Finset (ℕ × ℕ),
      H.card ≤ omitterHullBudget n u v B D ∧ Q.card ≤ (B \ D).card*(D \ B).card ∧
      ((B ∩ D).erase v) ⊆ H ∧ (∀ q ∈ Q, APForcesAnchor u v q.1 q.2) ∧
      (∀ x ∈ B \ D, ∀ y ∈ D \ B, x ∈ H ∨ y ∈ H ∨ (x,y) ∈ Q) := by
  let L := B \ D
  let R := D \ B
  let I := (B ∩ D).erase v
  have hoff x (hx : x ∈ Icc 1 n) : offsetMagnitude u x ≤ n := by
    have hu' := (mem_Icc.mp hu).2
    have hx' := (mem_Icc.mp hx).2
    rcases le_total u x with h | h
    · rw [right_offset h]
      omega
    · rw [left_offset h]
      omega
  obtain ⟨H,hH,hcard,hbad⟩ := unoriented_cross_contacts_vertex_cover
    (L := L) (R := R) (u := u) (v := v) (l := n) (r := n)
    (fun x hx => ⟨fun he => huB (he ▸ (mem_sdiff.mp hx).1),hoff x (hB (mem_sdiff.mp hx).1)⟩)
    (fun y hy => ⟨fun he => huD (he ▸ (mem_sdiff.mp hy).1),hoff y (hD (mem_sdiff.mp hy).1)⟩)
  let Q := (L ×ˢ R).filter (fun p => crossHullTest u v p.1 p.2)
  refine ⟨I ∪ H,union_subset ((erase_subset _ _).trans inter_subset_union)
    (hH.trans (union_subset (sdiff_subset.trans subset_union_left)
      (sdiff_subset.trans subset_union_right))),Q,
    (card_union_le _ _).trans (Nat.add_le_add_left hcard _),?_ ,
    subset_union_left,?_ ,?_⟩
  · exact (card_le_card (filter_subset _ _)).trans_eq (card_product _ _)
  · intro q hq
    exact ap_forces_anchor_of_crossHullTest (mem_filter.mp hq).2
  · intro x hx y hy
    by_cases h : crossHullTest u v x y
    · exact Or.inr (Or.inr (mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,h⟩))
    · rcases hbad (x,y) (mem_product.mpr ⟨hx,hy⟩) with h' | h'
      · exact Or.inl (mem_union_right _ h')
      · rcases h' with hyH | hf
        · exact Or.inr (Or.inl (mem_union_right _ hyH))
        · exact (h hf).elim

/-- Arbitrary omitter wings are permitted. The budget pays span failures
and residue failures through their direct contact cover. -/
theorem two_point_unoriented_omitter_wings_at_820 {n u v : ℕ}
    {F : Finset (Finset ℕ)} {B D E G : Finset ℕ}
    (hn : 820 ≤ n) (hF : Admissible n F) (hu : u ∈ Icc 1 n) (hv : v ∈ Icc 1 n)
    (huv : u ≠ v) (hcover : ∀ A ∈ F, u ∈ A ∨ v ∈ A)
    (hB : B ∈ F) (hD : D ∈ F) (hE : E ∈ F) (hG : G ∈ F)
    (huB : u ∉ B) (huD : u ∉ D) (hvE : v ∉ E) (hvG : v ∉ G)
    (hbudget : 30*((omitterHullBudget n u v B D+omitterHullBudget n v u E G)*n+
      (B \ D).card*(D \ B).card+(E \ G).card*(G \ E).card) ≤ n^2) :
    F.card ≤ n.choose 2+1 := by
  have hground A (hA : A ∈ F) : A ⊆ Icc 1 n :=
    fun x hx => mem_Icc.mpr (hF.1.1.1 A hA x hx)
  obtain ⟨H,hH,Q,hHC,hQC,hI,hQ,hw⟩ :=
    omitter_hull_catalogues (v := v) hu (hground B hB) (hground D hD) huB huD
  obtain ⟨K,hK,R,hKC,hRC,hJ,hR,hz⟩ :=
    omitter_hull_catalogues (v := u) hv (hground E hE) (hground G hG) hvE hvG
  have hHu : u ∉ H := fun h => (mem_union.mp (hH h)).elim huB huD
  have hKv : v ∉ K := fun h => (mem_union.mp (hK h)).elim hvE hvG
  have hHC' : (insert v H).card-1 ≤ omitterHullBudget n u v B D := by
    have hh := card_insert_le v H
    omega
  apply two_point_forced_cross_contacts_at_820 hn hF hu hv hcover
    (H := insert v H) (K := K) (Q := Q) (R := R)
    (by simp [huv,hHu]) (mem_insert_self _ _) hKv hQ hR
  · intro A hA _ hvA
    rcases opposite_omitter_wings_route hF hA hB hD hvA hI hw with h | h
    · obtain ⟨x,hx⟩ := h
      exact Or.inl ⟨x,mem_inter.mpr ⟨(mem_inter.mp hx).1,mem_insert_of_mem (mem_inter.mp hx).2⟩⟩
    · exact Or.inr h.2
  · intro A hA _ huA
    rcases opposite_omitter_wings_route hF hA hE hG huA hJ hz with h | h
    · exact Or.inl h
    · exact Or.inr h.2
  · refine (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add ?_ hQC) hRC)).trans hbudget
    exact Nat.mul_le_mul_right n (Nat.add_le_add hHC' hKC)

#print axioms two_point_unoriented_omitter_wings_at_820

#print axioms unoriented_cross_contacts_vertex_cover
#print axioms unoriented_cross_contacts_missing_hull_count

end Erdos272.Nonstarred.Cutoff820
