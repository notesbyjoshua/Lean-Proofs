import Nonstarred.Cutoff820.CoreThreshold.SharpLeaf

namespace Erdos272.Nonstarred.Cutoff820
open Finset

theorem pair_row_strict {n c : ℕ} {F : Finset (Finset ℕ)} {B W : Finset ℕ}
    (hn : 820 ≤ n) (hF : Admissible n F) (hcore : shortCore n F 3 = {c})
    (hw : W ∈ F) (hs : W.card = 2)
    (hB : B ∈ F) (hcB : c ∉ B) (hb : B.card ≤ 58) :
    F.card ≤ n.choose 2+1 := by
  refine strict_contact_exclusion (q := 2) hn hF (by decide : 2 ≤ 3)
    hcore (mem_singleton_self c) hw (by omega) hcore hB hcB ?_ (by decide)
    (Or.inr ⟨by decide,by unfold fitsContacts; omega⟩)
  rw [card_singleton]
  omega

/-- First collapse and first empty level in any putative counterexample.
No assumption that a pair or a triple occurs is needed. -/
theorem strict_thresholds {n : ℕ} {F : Finset (Finset ℕ)}
    (hn : 820 ≤ n) (hF : Admissible n F) (hlarge : n.choose 2+1 < F.card) :
    ∃ r s c : ℕ, r ≤ s ∧ 6 < s ∧ s+(3*n+2)/10 < n ∧
      (shortCore n F r).card ≤ 1 ∧ (∀ j < r, 1 < (shortCore n F j).card) ∧
      shortCore n F s = ∅ ∧ c ∈ shortCore n F (s-1) ∧
      (∃ B ∈ F, c ∉ B ∧ B.card = s) ∧
      (r ≤ 3 → fourPairCap n < s ∧ (∀ W ∈ F, W.card = 2 → 59 ≤ s)) ∧
      (r ≤ 4 → 47 ≤ s ∧ (n ≤ 900 → 48 ≤ s)) ∧
      ((shortCore n F 3).card = 2 →
        (r ≤ 4 → fourPairCap n < s) ∧ (r ≤ 5 → fourPairCap n < s+2) ∧
        (r ≤ 6 → 52 ≤ s) ∧ (r ≤ 7 → 51 ≤ s) ∧ (r ≤ 8 → 49 ≤ s) ∧
        (r ≤ 9 → 47 ≤ s ∧ (n ≤ 900 → 48 ≤ s))) ∧
      ((shortCore n F 3).card = 3 → (r ≤ 4 → 52 ≤ s) ∧ (r ≤ 5 → 49 ≤ s)) := by
  obtain ⟨r,s,c,hrs,hs6,hu,hr,hfirst,hs,hc,⟨B,hB,hcB,hsize⟩,hm,_,_⟩ :=
    counterexample_two_level_restrictions hn hF hlarge
  have single (j : ℕ) (hj : r ≤ j) (hjs : j < s) : shortCore n F j = {c} := by
    have hcj := shortCore_antitone (by omega : j ≤ s-1) hc
    have hle := (card_le_card (shortCore_antitone (n := n) (F := F) hj)).trans hr
    exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hcj) (by simpa using hle)).symm
  have hshared (hh : (shortCore n F 3).card = 2 ∨ (shortCore n F 3).card = 3) :
      3 < r ∧ 12 < s := by
    constructor
    · by_contra! h
      have := (card_le_card (shortCore_antitone (n := n) (F := F) h)).trans hr
      omega
    · by_contra! h
      have he : shortCore n F 3 = Icc 1 n := by
        ext x
        refine ⟨fun hx => (mem_shortCore.mp hx).1,fun hx =>
          mem_shortCore.mpr ⟨hx,fun A hA ha => ?_⟩⟩
        exact (not_lt_of_ge (Nat.mul_le_mul ha h) (hm A hA)).elim
      rw [he,Nat.card_Icc,Nat.add_sub_cancel] at hh
      omega
  refine ⟨r,s,c,hrs,hs6,hu,hr,hfirst,hs,hc,⟨B,hB,hcB,hsize⟩,?_,?_,?_,?_⟩
  · intro h3
    have he := single 3 h3 (by omega)
    constructor
    · have hno := mt (singleton_three_57 hn hF he hB hcB) (not_le_of_gt hlarge)
      omega
    · intro W hw hsW
      have hno := mt (pair_row_strict hn hF he hw hsW hB hcB) (not_le_of_gt hlarge)
      omega
  · intro h4
    have hno := mt (singleton_four_strict hn hF (single 4 h4 (by omega)) hB hcB)
      (not_le_of_gt hlarge)
    omega
  · intro h2
    obtain ⟨h3,ht⟩ := hshared (Or.inl h2)
    by_cases h9 : r ≤ 9
    swap
    · omega
    have he := single r le_rfl (by omega)
    have h5 (h : r ≤ 5) := mt (shared_three_five hn hF h2 h3.le he h hB hcB)
      (not_le_of_gt hlarge)
    have hno := mt (shared_three_strict hn hF h3.le he hB hcB) (not_le_of_gt hlarge)
    refine ⟨fun h => ?_,fun h => ?_,?_⟩
    · have := h5 (by omega)
      omega
    · have := h5 h
      omega
    · omega
  · intro ht
    obtain ⟨h3,_⟩ := hshared (Or.inr ht)
    by_cases h5 : r ≤ 5
    · have hno := mt (shared_three_strict hn hF h3.le (single r le_rfl (by omega)) hB hcB)
        (not_le_of_gt hlarge)
      omega
    · omega

#print axioms pair_row_strict
#print axioms strict_thresholds
end Erdos272.Nonstarred.Cutoff820
