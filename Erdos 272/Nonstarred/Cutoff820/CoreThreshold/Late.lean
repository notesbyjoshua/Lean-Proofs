import Nonstarred.Cutoff820.CoreThreshold.StrictThresholds

namespace Erdos272.Nonstarred.Cutoff820
open Finset

private def latePrice (n : ℕ) :=
  if n ≤ 900 then 6*(n+310) else if n ≤ 1080 then 6*(n+374) else 11*n

private theorem late_pair {n x y : ℕ} {F S : Finset (Finset ℕ)}
    (hn : 820 ≤ n) (hF : Admissible n F) (hS : S ⊆ crookedMembers F)
    (hxy : x ≠ y) (hpair : ∀ A ∈ S, x ∈ A ∧ y ∈ A) :
    6*S.card ≤ latePrice n := by
  unfold latePrice
  split
  · exact strict_pair_cost (by assumption) hF hS hxy hpair
  split
  · exact wide_pair_cost (by assumption) hF hS hxy hpair
  · exact crooked_fixed_pair_scaled hn hF hS hxy hpair

private theorem late_budget_bound {n b q : ℕ} (hn : 820 ≤ n)
    (h : 5670*b+8269*q ≤ 327500) :
    5670*b*n+1000*(q*latePrice n) ≤ coreAllowance n*n := by
  have aux (v : ℕ) (hp : 1000*latePrice n ≤ v*n)
      (hu : 5670*b+v*q ≤ coreAllowance n) :
      5670*b*n+1000*(q*latePrice n) ≤ coreAllowance n*n := by
    linarith only [Nat.mul_le_mul_left q hp,Nat.mul_le_mul_right n hu]
  by_cases h1 : n ≤ 900
  · apply aux 8269
    · rw [latePrice,if_pos h1]
      omega
    · unfold coreAllowance
      rw [if_pos (by omega : n < 1350)]
      exact h.trans (le_max_left _ _)
  by_cases h2 : n ≤ 1080
  · apply aux 8500
    · rw [latePrice,if_neg h1,if_pos h2]
      omega
    · unfold coreAllowance
      rw [if_pos (by omega : n < 1350)]
      exact le_trans (by omega) (le_max_right _ _)
  apply aux 11000
  · rw [latePrice,if_neg h1,if_neg h2]
    omega
  · unfold coreAllowance
    split
    · exact le_trans (by omega) (le_max_right _ _)
    · omega

/-- A later core may be empty. Its missing sites still supply contacts. -/
theorem late_exclusion {n k c r q : ℕ} {F : Finset (Finset ℕ)}
    {W B H : Finset ℕ} (hn : 820 ≤ n) (hF : Admissible n F)
    (hk : 2 ≤ k) (hH : shortCore n F k = H) (hc : c ∈ H)
    (hw : W ∈ F) (hs : W.card ≤ k) (hr : shortCore n F r ⊆ {c})
    (hB : B ∈ F) (hcB : c ∉ B)
    (hq : (H.card-1)*(if c ∈ shortCore n F r then r-1 else r)
        +(W.card-H.card)*(k-H.card) ≤ q)
    (hb : 5670*B.card+8269*q ≤ 327500) :
    F.card ≤ n.choose 2+1 := by
  have hcg := mem_shortCore.mp (show c ∈ shortCore n F k by rwa [hH])
  have hy Y hY ha := (contact_subset_at_cost (cost := latePrice n) hF
    (fun h => late_pair hn hF h) hH hc hw hs hr Y hY ha).trans (Nat.mul_le_mul_right _ hq)
  exact weighted_count_at_cost (loss := 0) hn hF hcg.1
    (fun A hA he => hcg.2 A hA (by omega)) hB hcB (by omega) hy
    (fun P hPF hP => by simpa using genuine_ap_stock_bound hF hPF hP)
    (by simpa using late_budget_bound hn hb)

private theorem late_minimum {r s h : ℕ} (hrs : r ≤ s) (hr : 3 < r)
    (hh : h = 2 ∨ h = 3)
    (hb : 327500 < 5670*s+8269*((h-1)*(if r < s then r-1 else r)+(3-h)*(3-h))) :
    (h = 2 → 23 ≤ s ∧ (r < s → 25 ≤ s) ∧
      327500 < 5670*s+8269*(if r < s then r else r+1)) ∧
    (h = 3 → 15 ≤ s ∧ (r < s → 17 ≤ s) ∧
      327500 < 5670*s+16538*(if r < s then r-1 else r)) := by
  rcases hh with rfl | rfl <;> by_cases hlt : r < s <;>
    simp [hlt] at hb ⊢ <;> omega

theorem late_thresholds {n : ℕ} {F : Finset (Finset ℕ)}
    (hn : 820 ≤ n) (hF : Admissible n F) (hlarge : n.choose 2+1 < F.card)
    (hh : (shortCore n F 3).card = 2 ∨ (shortCore n F 3).card = 3) :
    ∃ r s : ℕ, r ≤ s ∧ (shortCore n F r).card ≤ 1 ∧
      (∀ j < r, 1 < (shortCore n F j).card) ∧ shortCore n F s = ∅ ∧
      (shortCore n F (s-1)).Nonempty ∧
      ((shortCore n F 3).card = 2 → 23 ≤ s ∧ (r < s → 25 ≤ s) ∧
        327500 < 5670*s+8269*(if r < s then r else r+1)) ∧
      ((shortCore n F 3).card = 3 → 15 ≤ s ∧ (r < s → 17 ≤ s) ∧
        327500 < 5670*s+16538*(if r < s then r-1 else r)) := by
  have hex : ∃ A ∈ F, A.card ≤ 3 := by
    by_contra! h
    have he : shortCore n F 3 = Icc 1 n := by
      ext x
      exact ⟨fun hx => (mem_shortCore.mp hx).1,fun hx =>
        mem_shortCore.mpr ⟨hx,fun A hA ha => (not_lt_of_ge ha (h A hA)).elim⟩⟩
    rw [he,Nat.card_Icc,Nat.add_sub_cancel] at hh
    omega
  obtain ⟨W,hw,hsw⟩ := hex
  obtain ⟨r,s,c,hrs,hs6,_,hr,hfirst,hs,hc,⟨B,hB,hcB,hsize⟩,_⟩ := strict_thresholds hn hF hlarge
  have hc3 := shortCore_antitone (by omega : 3 ≤ s-1) hc
  have he : c ∈ shortCore n F r ↔ r < s := by
    constructor
    · intro h
      by_contra! hle
      rw [show r = s by omega,hs] at h
      simp at h
    · exact fun h => shortCore_antitone (by omega : r ≤ s-1) hc
  have hsub : shortCore n F r ⊆ {c} := by
    by_cases h : r < s
    · have heq := eq_of_subset_of_card_le (singleton_subset_iff.mpr (he.mpr h)) (by simpa using hr)
      rw [← heq]
    · rw [show r = s by omega,hs]
      exact empty_subset _
  have hr3 : 3 < r := by
    by_contra! h
    have := (card_le_card (shortCore_antitone (n := n) (F := F) h)).trans hr
    omega
  refine ⟨r,s,hrs,hr,hfirst,hs,⟨c,hc⟩,late_minimum hrs hr3 hh ?_⟩
  apply lt_of_not_ge
  intro hb
  apply not_le_of_gt hlarge
  rw [← hsize] at hb
  refine late_exclusion hn hF (by decide : 2 ≤ 3) rfl hc3 hw hsw hsub hB hcB ?_ hb
  simp only [he,hsize]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hsw _)) _

#print axioms late_exclusion
#print axioms late_thresholds
end Erdos272.Nonstarred.Cutoff820
