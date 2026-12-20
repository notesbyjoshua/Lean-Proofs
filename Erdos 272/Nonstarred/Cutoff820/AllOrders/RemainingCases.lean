import Nonstarred.Cutoff820.AllOrders.ReferenceCertificates
import Nonstarred.Cutoff820.AllOrders.SmallBranches
import Nonstarred.Cutoff820.AllOrders.FewCeiling

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical
variable {n c r s : ℕ} {F : Finset (Finset ℕ)} {B : Finset ℕ}

def longRows (F : Finset (Finset ℕ)) := F \ shortRows F

/-- Deletion preserves the intersection property and all omitters of the
chosen centre. No assumption about a common point in the remainder is used. -/
theorem long_rows (hF : Admissible n F) (hs : 6 < s) (hc : c ∈ shortCore n F (s-1)) :
    SetValidNonempty n (longRows F) ∧
    (∀ A ∈ longRows F, 4 ≤ A.card) ∧
    (∀ A ∈ F, c ∉ A → A ∈ longRows F ∧ s ≤ A.card) ∧
    (longRows F).card + (shortRows F).card = F.card := by
  have hsub : longRows F ⊆ F := sdiff_subset
  have hv : SetValidNonempty n (longRows F) :=
    ⟨⟨fun A ha => hF.1.1.1 A (hsub ha),
      fun A ha D hd => hF.1.1.2 A (hsub ha) D (hsub hd)⟩,fun A ha => hF.1.2 A (hsub ha)⟩
  refine ⟨hv,?_,?_,card_sdiff_add_card_eq_card (filter_subset _ _)⟩
  · intro A ha
    have h : ¬ A.card ≤ 3 := fun hl => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨hsub ha,hl⟩)
    omega
  · intro A ha ho
    have hmin : s ≤ A.card := by
      by_contra! h
      exact ho ((mem_shortCore.mp hc).2 A ha (by omega))
    refine ⟨mem_sdiff.mpr ⟨ha,?_⟩,hmin⟩
    intro h
    have h' : A.card ≤ 3 := (mem_filter.mp h).2
    omega

theorem small_elementary (hn : 820 ≤ n) (hF : Admissible n F)
    (hrs : r ≤ s) (hs : 6 < s) (hu : s+(3*n+2)/10 < n)
    (hr : (shortCore n F r).card ≤ 1) (hfirst : ∀ j < r, 1 < (shortCore n F j).card)
    (he : shortCore n F s = ∅) (hc : c ∈ shortCore n F (s-1))
    (hb : B ∈ F) (ho : c ∉ B) (hsize : B.card = s)
    (hl : 400*s^2 < 729*n)
    (hcase : r ≤ 6 ∨ (∃ A ∈ F, A.card = 2) ∨ 1 < (shortRows F).card) :
    F.card ≤ n.choose 2+1 := by
  by_cases hd : n-1 < (shortRows F).card
  · exact Reference.dense_upper hn hF hd
  refine small_budget hn hF hrs hl hfirst (le_of_not_gt hd) ?_
  by_cases h : r ≤ 6
  · exact six_contacts hF hrs h hr he hc hb ho hsize hn hs
  · exact two_short_contacts hF hrs (by omega) (by omega) hr he hc hb ho hsize
      hfirst (hcase.resolve_left h)

/-- Necessary conditions on any violation at or above 820, with both
thresholds and the same shortest omitter in the original and reduced families. -/
theorem remaining_cases (hn : 820 ≤ n) (hF : Admissible n F)
    (hbig : n.choose 2+1 < F.card) :
    ∃ r s c B, 2 ≤ r ∧ r ≤ s ∧ 6 < s ∧ s+(3*n+2)/10 < n ∧
      (shortCore n F r).card ≤ 1 ∧ (∀ j < r, 1 < (shortCore n F j).card) ∧
      shortCore n F s = ∅ ∧ c ∈ shortCore n F (s-1) ∧
      B ∈ longRows F ∧ c ∉ B ∧ B.card = s ∧
      SetValidNonempty n (longRows F) ∧ (∀ A ∈ longRows F, 4 ≤ A.card) ∧
      (∀ A ∈ F, c ∉ A → A ∈ longRows F ∧ s ≤ A.card) ∧
      (longRows F).card + (shortRows F).card = F.card ∧
      (shortRows F).card ≤ n-1 ∧
      PriceTests n r (n-2) F ∧ PriceTests n s (contactBudget n s) F ∧
      ((400*s^2 < 729*n ∧ 6 < r ∧ (∀ A ∈ F, 3 ≤ A.card) ∧ (shortRows F).card ≤ 1) ∨
       (729*n ≤ 400*s^2 ∧ 2*s^2 ≤ 5*n ∧ ¬ OmitterCharge n s c F) ∨
       5*n < 2*s^2) := by
  obtain ⟨r,s,c,hr₂,hrs,hs,hu,hr,hfirst,he,hc,⟨B,hb,ho,hsize⟩,hp,hq,_⟩ :=
    rank_witnesses hn hF hbig
  have hfew : (shortRows F).card ≤ n-1 :=
    le_of_not_gt (fun h => (not_le_of_gt hbig) (Reference.dense_upper hn hF h))
  obtain ⟨hv,hmin,hom,hcard⟩ := long_rows hF hs hc
  refine ⟨r,s,c,B,hr₂,hrs,hs,hu,hr,hfirst,he,hc,(hom B hb ho).1,ho,hsize,hv,hmin,hom,
    hcard,hfew,hp,hq,?_⟩
  rcases lt_or_ge (400*s^2) (729*n) with h|h
  · have bad := mt (small_elementary hn hF hrs hs hu hr hfirst he hc hb ho hsize h)
      (not_le_of_gt hbig)
    refine Or.inl ⟨h,lt_of_not_ge (fun h' => bad (Or.inl h')),?_,
      le_of_not_gt (fun h' => bad (Or.inr (Or.inr h')))⟩
    intro A ha
    have := row_min hF A ha
    by_contra! h'
    exact bad (Or.inr (Or.inl ⟨A,ha,by omega⟩))
  · right
    rcases le_or_gt (2*s^2) (5*n) with h'|h'
    · refine Or.inl ⟨h,h',fun hy => ?_⟩
      have := few_ceiling hn hF hfew (mem_shortCore.mp hc).1 hb ho hsize h h' hy
      omega
    · exact Or.inr h'

#print axioms long_rows
#print axioms small_elementary
#print axioms remaining_cases
end Erdos272.Nonstarred.Cutoff820.AllOrders
