import Nonstarred.Cutoff820.LargeExclusiveSplit

namespace Erdos272.Nonstarred.Cutoff820

open Finset

def crossDivisors (l r g : ℕ) : Finset ℕ :=
  (Icc 2 (min l r)).filter (fun d => ¬ d ∣ g)

def leftCrossMultiples (u d : ℕ) (L : Finset ℕ) : Finset ℕ :=
  L.filter (fun x => d ∣ u-x)

def rightCrossMultiples (u d : ℕ) (R : Finset ℕ) : Finset ℕ :=
  R.filter (fun y => d ∣ y-u)

def crossContactGap (u v : ℕ) : ℕ := max u v-min u v

def badCrossContacts (u v : ℕ) (L R : Finset ℕ) : Finset (ℕ × ℕ) :=
  (L ×ˢ R).filter (fun p => v ∉ tripleHull p.1 u p.2)

private theorem card_filter_divisibility_le {S : Finset ℕ} {f : ℕ → ℕ} {m d : ℕ}
    (hd : 0 < d) (hf : ∀ z ∈ S, 0 < f z ∧ f z ≤ m)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y) :
    (S.filter (fun x => d ∣ f x)).card ≤ m/d := by
  have h : (S.filter (fun x => d ∣ f x)).card ≤ (Icc 1 (m/d)).card := by
    apply card_le_card_of_injOn (fun x => f x/d)
    · intro x hx
      obtain ⟨hm,hdiv⟩ := mem_filter.mp hx
      obtain ⟨hp,hle⟩ := hf x hm
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp hdiv) hd,
        Nat.div_le_div_right hle⟩
    · intro x hx y hy he
      obtain ⟨hxS,hxd⟩ := mem_filter.mp hx
      obtain ⟨hyS,hyd⟩ := mem_filter.mp hy
      have he' := congrArg (fun a : ℕ => a*d) he
      change (f x/d)*d = (f y/d)*d at he'
      rw [Nat.div_mul_cancel hxd,Nat.div_mul_cancel hyd] at he'
      exact hinj x hxS y hyS he'
  simpa only [Nat.card_Icc,Nat.add_sub_cancel] using h

private theorem left_cross_multiples_card {L : Finset ℕ} {u l d : ℕ} (hd : 0 < d)
    (hl : ∀ x ∈ L, x < u ∧ u-x ≤ l ∧ x ≤ u) :
    (leftCrossMultiples u d L).card ≤ l/d := by
  apply card_filter_divisibility_le hd (fun x hx => ⟨by have := (hl x hx).1; omega,
    (hl x hx).2.1⟩)
  intro x hx y hy he
  have := (hl x hx).1
  have := (hl y hy).1
  omega

private theorem right_cross_multiples_card {R : Finset ℕ} {u r d : ℕ} (hd : 0 < d)
    (hr : ∀ y ∈ R, u < y ∧ y-u ≤ r ∧ u ≤ y) :
    (rightCrossMultiples u d R).card ≤ r/d := by
  apply card_filter_divisibility_le hd (fun y hy => ⟨by have := (hr y hy).1; omega,
    (hr y hy).2.1⟩)
  intro x hx y hy he
  have := (hr x hx).1
  have := (hr y hy).1
  omega

theorem straddling_contact_hull_iff {x u y v : ℕ} (hxu : x ≤ u) (huy : u ≤ y)
    (hxv : x ≤ v) (hvy : v ≤ y) :
    v ∈ tripleHull x u y ↔ (u-x).gcd (y-u) ∣ crossContactGap u v := by
  rw [tripleHull,mem_filter]
  simp only [mem_Icc,hxv,hvy,true_and]
  rw [show y-x=(y-u)+(u-x) by omega,Nat.gcd_add_self_right]
  have hd : (u-x).gcd (y-u) ∣ u-x := Nat.gcd_dvd_left _ _
  rcases le_total u v with h | h
  · rw [crossContactGap,max_eq_right h,min_eq_left h]
    constructor
    · intro hv
      rw [show v-u=(v-x)-(u-x) by omega]
      exact Nat.dvd_sub hv hd
    · intro hv
      rw [show v-x=(v-u)+(u-x) by omega]
      exact Nat.dvd_add hv hd
  · rw [crossContactGap,max_eq_left h,min_eq_right h]
    constructor
    · intro hv
      rw [show u-v=(u-x)-(v-x) by omega]
      exact Nat.dvd_sub hd hv
    · intro hv
      rw [show v-x=(u-x)-(u-v) by omega]
      exact Nat.dvd_sub hd hv

private theorem bad_contact_class {L R : Finset ℕ} {l r u v : ℕ}
    (hl : ∀ x ∈ L, x < u ∧ u-x ≤ l ∧ x ≤ v)
    (hr : ∀ y ∈ R, u < y ∧ y-u ≤ r ∧ v ≤ y)
    {p : ℕ × ℕ} (hp : p ∈ badCrossContacts u v L R) :
    ∃ d ∈ crossDivisors l r (crossContactGap u v),
      p ∈ leftCrossMultiples u d L ×ˢ rightCrossMultiples u d R := by
  obtain ⟨hpLR,hbad⟩ := mem_filter.mp hp
  obtain ⟨hxL,hyR⟩ := mem_product.mp hpLR
  obtain ⟨hxu,hxl,hxv⟩ := hl _ hxL
  obtain ⟨huy,hyr,hvy⟩ := hr _ hyR
  let d := (u-p.1).gcd (p.2-u)
  have hdnot : ¬ d ∣ crossContactGap u v := fun h =>
    hbad ((straddling_contact_hull_iff hxu.le huy.le hxv hvy).2 h)
  have hxpos : 0 < u-p.1 := by omega
  have hypos : 0 < p.2-u := by omega
  have hdx : d ∣ u-p.1 := Nat.gcd_dvd_left _ _
  have hdy : d ∣ p.2-u := Nat.gcd_dvd_right _ _
  have hd2 : 2 ≤ d := by
    have hp := Nat.pos_of_dvd_of_pos hdx hxpos
    by_contra! hn
    have he : d = 1 := by omega
    exact hdnot (he ▸ one_dvd _)
  exact ⟨d,mem_filter.mpr ⟨mem_Icc.mpr ⟨hd2,le_min
      ((Nat.le_of_dvd hxpos hdx).trans hxl) ((Nat.le_of_dvd hypos hdy).trans hyr)⟩,hdnot⟩,
    mem_product.mpr ⟨mem_filter.mpr ⟨hxL,hdx⟩,mem_filter.mpr ⟨hyR,hdy⟩⟩⟩

/-- Bad straddling contacts lie in the union of the common-divisor rectangles
whose divisor fails to divide the anchor gap. -/
theorem bad_straddling_contact_count {L R : Finset ℕ} {l r u v : ℕ}
    (hl : ∀ x ∈ L, x < u ∧ u-x ≤ l ∧ x ≤ v)
    (hr : ∀ y ∈ R, u < y ∧ y-u ≤ r ∧ v ≤ y) :
    (badCrossContacts u v L R).card ≤
      ∑ d ∈ crossDivisors l r (crossContactGap u v), (l/d)*(r/d) := by
  let D := crossDivisors l r (crossContactGap u v)
  let S := fun d => leftCrossMultiples u d L ×ˢ rightCrossMultiples u d R
  have hs : badCrossContacts u v L R ⊆ D.biUnion S := by
    intro p hp
    exact mem_biUnion.mpr (bad_contact_class hl hr hp)
  refine (card_le_card hs).trans (card_biUnion_le.trans (sum_le_sum ?_))
  intro d hd
  have hd0 : 0 < d := by have := (mem_Icc.mp (mem_filter.mp hd).1).1; omega
  rw [show (S d).card = (leftCrossMultiples u d L).card*(rightCrossMultiples u d R).card
    from card_product _ _]
  exact Nat.mul_le_mul
    (left_cross_multiples_card hd0 (fun x hx => ⟨(hl x hx).1,(hl x hx).2.1,(hl x hx).1.le⟩))
    (right_cross_multiples_card hd0 (fun y hy => ⟨(hr y hy).1,(hr y hy).2.1,(hr y hy).1.le⟩))

/-- Taking the smaller side of every bad rectangle covers all bad contacts. -/
theorem straddling_bad_contacts_vertex_cover {L R : Finset ℕ} {l r u v : ℕ}
    (hl : ∀ x ∈ L, x < u ∧ u-x ≤ l ∧ x ≤ v)
    (hr : ∀ y ∈ R, u < y ∧ y-u ≤ r ∧ v ≤ y) :
    ∃ H ⊆ L ∪ R, H.card ≤ ∑ d ∈ crossDivisors l r (crossContactGap u v), min (l/d) (r/d) ∧
      ∀ p ∈ badCrossContacts u v L R, p.1 ∈ H ∨ p.2 ∈ H := by
  let D := crossDivisors l r (crossContactGap u v)
  let A := fun d => leftCrossMultiples u d L
  let B := fun d => rightCrossMultiples u d R
  let C := fun d => if (A d).card ≤ (B d).card then A d else B d
  refine ⟨D.biUnion C,?_,?_,?_⟩
  · intro x hx
    obtain ⟨d,_,hxd⟩ := mem_biUnion.mp hx
    by_cases he : (A d).card ≤ (B d).card
    · exact mem_union_left _ (mem_filter.mp (show x ∈ A d by simpa only [C,he,if_true] using hxd)).1
    · exact mem_union_right _ (mem_filter.mp (show x ∈ B d by simpa only [C,he,if_false] using hxd)).1
  · refine card_biUnion_le.trans (sum_le_sum ?_)
    intro d hd
    have hd0 : 0 < d := by have := (mem_Icc.mp (mem_filter.mp hd).1).1; omega
    have hA : (A d).card ≤ l/d :=
      left_cross_multiples_card hd0 (fun x hx => ⟨(hl x hx).1,(hl x hx).2.1,(hl x hx).1.le⟩)
    have hB : (B d).card ≤ r/d :=
      right_cross_multiples_card hd0 (fun y hy => ⟨(hr y hy).1,(hr y hy).2.1,(hr y hy).1.le⟩)
    by_cases he : (A d).card ≤ (B d).card
    · simpa only [C,he,if_true] using le_min hA (he.trans hB)
    · simpa only [C,he,if_false] using le_min ((Nat.le_of_not_ge he).trans hA) hB
  · intro p hp
    obtain ⟨d,hd,hpD⟩ := bad_contact_class hl hr hp
    obtain ⟨hx,hy⟩ := mem_product.mp hpD
    by_cases he : (A d).card ≤ (B d).card
    · exact Or.inl (mem_biUnion.mpr ⟨d,hd,by simpa only [C,he,if_true] using hx⟩)
    · exact Or.inr (mem_biUnion.mpr ⟨d,hd,by simpa only [C,he,if_false] using hy⟩)

def outsideCrossSites (v : ℕ) (L R : Finset ℕ) : Finset ℕ :=
  L.filter (fun x => v < x) ∪ R.filter (fun y => y < v)

def crossCoverBudget (u v l r : ℕ) (L R : Finset ℕ) : ℕ :=
  (outsideCrossSites v L R).card +
    ∑ d ∈ crossDivisors l r (crossContactGap u v), min (l/d) (r/d)

/-- Contacts that fail the span test are covered by the outside sites.
Inside the span, only the exceptional common divisors need a cover. -/
theorem oriented_bad_contacts_vertex_cover {L R : Finset ℕ} {l r u v : ℕ}
    (hl : ∀ x ∈ L, x < u ∧ u-x ≤ l)
    (hr : ∀ y ∈ R, u < y ∧ y-u ≤ r) :
    ∃ H ⊆ L ∪ R, H.card ≤ crossCoverBudget u v l r L R ∧
      ∀ p ∈ badCrossContacts u v L R, p.1 ∈ H ∨ p.2 ∈ H := by
  let L' := L.filter (fun x => x ≤ v)
  let R' := R.filter (fun y => v ≤ y)
  let O := outsideCrossSites v L R
  obtain ⟨H,hH,hcard,hcover⟩ := straddling_bad_contacts_vertex_cover (L := L') (R := R')
    (u := u) (l := l) (r := r) (v := v)
    (fun x hx => ⟨(hl x (mem_filter.mp hx).1).1,(hl x (mem_filter.mp hx).1).2,(mem_filter.mp hx).2⟩)
    (fun y hy => ⟨(hr y (mem_filter.mp hy).1).1,(hr y (mem_filter.mp hy).1).2,(mem_filter.mp hy).2⟩)
  refine ⟨O ∪ H,union_subset (union_subset
    ((filter_subset _ _).trans subset_union_left) ((filter_subset _ _).trans subset_union_right))
      (hH.trans (union_subset
        ((filter_subset _ _).trans subset_union_left) ((filter_subset _ _).trans subset_union_right))),
    (card_union_le _ _).trans (Nat.add_le_add_left hcard _),?_⟩
  intro p hp
  obtain ⟨hpLR,hbad⟩ := mem_filter.mp hp
  obtain ⟨hxL,hyR⟩ := mem_product.mp hpLR
  by_cases hxl : p.1 ≤ v
  · by_cases hyr : v ≤ p.2
    · have hp' : p ∈ badCrossContacts u v L' R' :=
        mem_filter.mpr ⟨mem_product.mpr
          ⟨mem_filter.mpr ⟨hxL,hxl⟩,mem_filter.mpr ⟨hyR,hyr⟩⟩,hbad⟩
      exact (hcover p hp').imp (mem_union_right _) (mem_union_right _)
    · exact Or.inr (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hyR,by omega⟩)))
  · exact Or.inl (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hxL,by omega⟩)))

def omitterWingBudget (u v l r : ℕ) (B D : Finset ℕ) : ℕ :=
  ((B ∩ D).erase v).card + crossCoverBudget u v l r (B \ D) (D \ B)

private theorem omitter_wing_catalogues {u v l r : ℕ} {B D : Finset ℕ}
    (hl : ∀ x ∈ B \ D, x < u ∧ u-x ≤ l)
    (hr : ∀ y ∈ D \ B, u < y ∧ y-u ≤ r) :
    ∃ H ⊆ B ∪ D, ∃ Q : Finset (ℕ × ℕ),
      H.card ≤ omitterWingBudget u v l r B D ∧ Q.card ≤ (B \ D).card*(D \ B).card ∧
      ((B ∩ D).erase v) ⊆ H ∧ (∀ q ∈ Q, APForcesAnchor u v q.1 q.2) ∧
      (∀ x ∈ B \ D, ∀ y ∈ D \ B, x ∈ H ∨ y ∈ H ∨ (x,y) ∈ Q) := by
  let L := B \ D
  let R := D \ B
  let I := (B ∩ D).erase v
  obtain ⟨H,hH,hcard,hbad⟩ := oriented_bad_contacts_vertex_cover (v := v) hl hr
  let Q := (L ×ˢ R).filter (fun p => v ∈ tripleHull p.1 u p.2)
  refine ⟨I ∪ H, union_subset ((erase_subset _ _).trans inter_subset_union)
    (hH.trans (union_subset (sdiff_subset.trans subset_union_left)
      (sdiff_subset.trans subset_union_right))),Q,
    (card_union_le _ _).trans (Nat.add_le_add_left hcard _),?_ ,
    subset_union_left,?_ ,?_⟩
  · exact (card_le_card (filter_subset _ _)).trans_eq (card_product _ _)
  · intro q hq
    exact ap_forces_anchor_of_ordered_triple_hull (mem_filter.mp hq).2
  · intro x hx y hy
    by_cases h : v ∈ tripleHull x u y
    · exact Or.inr (Or.inr (mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,h⟩))
    · rcases hbad (x,y) (mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,h⟩) with h | h
      · exact Or.inl (mem_union_right _ h)
      · exact Or.inr (Or.inl (mem_union_right _ h))

/-- Apply the cover and the AP-forcing catalogue on both oriented pairs
of omitter wings. Intersections of the omitters may be noninterval. -/
theorem two_point_oriented_omitter_wings_at_820 {n u v l r s t : ℕ}
    {F : Finset (Finset ℕ)} {B D E G : Finset ℕ}
    (hn : 820 ≤ n) (hF : Admissible n F) (hu : u ∈ Icc 1 n) (hv : v ∈ Icc 1 n)
    (huv : u ≠ v) (hcover : ∀ A ∈ F, u ∈ A ∨ v ∈ A)
    (hB : B ∈ F) (hD : D ∈ F) (hE : E ∈ F) (hG : G ∈ F)
    (huB : u ∉ B) (huD : u ∉ D) (hvE : v ∉ E) (hvG : v ∉ G)
    (hl : ∀ x ∈ B \ D, x < u ∧ u-x ≤ l)
    (hr : ∀ y ∈ D \ B, u < y ∧ y-u ≤ r)
    (hs : ∀ x ∈ E \ G, x < v ∧ v-x ≤ s)
    (ht : ∀ y ∈ G \ E, v < y ∧ y-v ≤ t)
    (hbudget : 30*((omitterWingBudget u v l r B D+omitterWingBudget v u s t E G)*n+
      (B \ D).card*(D \ B).card+(E \ G).card*(G \ E).card) ≤ n^2) :
    F.card ≤ n.choose 2+1 := by
  obtain ⟨H,hH,Q,hHC,hQC,hI,hQ,hw⟩ := omitter_wing_catalogues (v := v) hl hr
  obtain ⟨K,hK,R,hKC,hRC,hJ,hR,hz⟩ := omitter_wing_catalogues (v := u) hs ht
  have hHu : u ∉ H := fun h => (mem_union.mp (hH h)).elim huB huD
  have hKv : v ∉ K := fun h => (mem_union.mp (hK h)).elim hvE hvG
  have hHC' : (insert v H).card-1 ≤ omitterWingBudget u v l r B D := by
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

#print axioms oriented_bad_contacts_vertex_cover
#print axioms two_point_oriented_omitter_wings_at_820

#print axioms bad_straddling_contact_count
#print axioms straddling_bad_contacts_vertex_cover

end Erdos272.Nonstarred.Cutoff820
