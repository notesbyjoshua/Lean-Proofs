import Nonstarred.Cutoff820.DivisorBudget.Singleton
import Nonstarred.Cutoff820.Bridge

namespace Erdos272.Nonstarred.Cutoff820

open Finset

private theorem fixed_pair_remainder {n x y : ℕ} {F S : Finset (Finset ℕ)}
    (hn : 820 ≤ n) (hF : Admissible n F) (hSF : S ⊆ F)
    (hsmall : ∀ A ∈ S, NonemptyAP A → A.card ≤ 2)
    (hxy : x ≠ y) (hpair : ∀ A ∈ S, x ∈ A ∧ y ∈ A) :
    6*S.card ≤ 11*n+6 := by
  classical
  let T := S.filter (fun A => ¬NonemptyAP A)
  have hTS : T ⊆ S := filter_subset _ _
  have ht := crooked_fixed_pair_scaled (S := T) hn hF
    (fun _ h => mem_filter.mpr ⟨hSF (hTS h),(mem_filter.mp h).2⟩)
    hxy (fun A h => hpair A (hTS h))
  have hs : S ⊆ insert ({x,y} : Finset ℕ) T := by
    intro A hA
    by_cases h : NonemptyAP A
    · have hsub : ({x,y} : Finset ℕ) ⊆ A := by
        simp [insert_subset_iff,(hpair A hA).1,(hpair A hA).2]
      have he := eq_of_subset_of_card_le hsub (by rw [card_pair hxy]; exact hsmall A hA h)
      exact mem_insert.mpr (Or.inl he.symm)
    · exact mem_insert_of_mem (mem_filter.mpr ⟨hA,h⟩)
  have hc := (card_le_card hs).trans (card_insert_le _ _)
  omega

/-- A transversal W and one omitter per site cover every row by
at most the sum of the chosen omitter sizes many fixed pairs. -/
theorem transversal_pair_budget_at_820 {n : ℕ} {F : Finset (Finset ℕ)} {W : Finset ℕ}
    (hn : 820 ≤ n) (hF : Admissible n F)
    (hmeet : ∀ A ∈ F, (A ∩ W).Nonempty)
    (B : ℕ → Finset ℕ) (hB : ∀ x ∈ W, B x ∈ F ∧ x ∉ B x)
    (hbudget : (∑ x ∈ W, (B x).card) ≤ 36) :
    F.card ≤ n.choose 2+1 := by
  classical
  let P := F.filter (fun A => 3 ≤ A.card ∧ NonemptyAP A)
  let R := F \ P
  have hRF : R ⊆ F := sdiff_subset
  have hp := genuine_ap_stock_bound hF (S := P) (filter_subset _ _)
    (fun _ h => (mem_filter.mp h).2)
  have hs A (hA : A ∈ R) (hap : NonemptyAP A) : A.card ≤ 2 := by
    by_contra! h
    exact (mem_sdiff.mp hA).2 (mem_filter.mpr ⟨hRF hA,h,hap⟩)
  have cover (T : Finset (Finset ℕ)) (D : Finset ℕ)
      (h : ∀ A ∈ T, (A ∩ D).Nonempty) :
      6*T.card ≤ ∑ x ∈ D, 6*(rootedMembers T x).card := by
    have ht : T ⊆ D.biUnion (rootedMembers T) := by
      intro A hA
      obtain ⟨x,hx⟩ := h A hA
      obtain ⟨hxA,hxD⟩ := mem_inter.mp hx
      exact mem_biUnion.mpr ⟨x,hxD,mem_filter.mpr ⟨hA,hxA⟩⟩
    rw [← mul_sum]
    exact Nat.mul_le_mul_left 6 ((card_le_card ht).trans card_biUnion_le)
  have hb x (hx : x ∈ W) : 6*(rootedMembers R x).card ≤ (B x).card*(11*n+6) := by
    have hX : rootedMembers R x ⊆ R := filter_subset _ _
    have hu := cover (rootedMembers R x) (B x) (fun _ h =>
      admissible_members_meet hF (hRF (hX h)) (hB x hx).1)
    apply hu.trans
    rw [show (B x).card*(11*n+6) = ∑ _ ∈ B x, (11*n+6) by simp]
    apply sum_le_sum
    intro y hy
    have hT : rootedMembers (rootedMembers R x) y ⊆ R := (filter_subset _ _).trans hX
    apply fixed_pair_remainder (x := x) (y := y) hn hF (hT.trans hRF)
      (fun A h => hs A (hT h)) (fun he => (hB x hx).2 (he.symm ▸ hy))
    exact fun _ h => ⟨(mem_filter.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩
  have hr := (cover R W (fun A h => hmeet A (hRF h))).trans (sum_le_sum hb)
  rw [← sum_mul] at hr
  have hr' := hr.trans (Nat.mul_le_mul_right _ hbudget)
  have hsplit : R.card+P.card = F.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have hcount : 6*(F.card : ℝ) ≤ 36*(11*(n : ℝ)+6)+6*genuineStock n := by
    exact_mod_cast (show 6*F.card ≤ 36*(11*n+6)+6*genuineStock n by omega)
  have hnR : (820 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hlog := mul_le_mul_of_nonneg_right (log_half_at_820 hn) hn0
  have hg := genuine_stock_log_bound (show 3 ≤ n by omega)
  have hquad := mul_nonneg hn0 (show 0 ≤ (n : ℝ)-820 by linarith)
  have hR : 2*(F.card : ℝ) ≤ (n : ℝ)*((n : ℝ)-1)+2 := by
    linarith only [hcount,hlog,hg,hquad,hnR]
  rw [← Nat.cast_one (R := ℝ),← Nat.cast_sub (show 1 ≤ n by omega)] at hR
  have hNat : 2*F.card ≤ n*(n-1)+2 := by exact_mod_cast hR
  rw [Nat.choose_two_right]
  omega

theorem small_member_empty_core_at_820 {n k : ℕ} {F : Finset (Finset ℕ)}
    {W : Finset ℕ} (hn : 820 ≤ n) (hF : Admissible n F)
    (hw : W ∈ F) (hempty : shortCore n F k = ∅) (hbudget : W.card*k ≤ 36) :
    F.card ≤ n.choose 2+1 := by
  classical
  have data x : ∃ D : Finset ℕ, x ∈ W → D ∈ F ∧ x ∉ D ∧ D.card ≤ k := by
    by_cases h : x ∈ W
    · obtain ⟨D,hd⟩ := shortCore_contact (mem_Icc.mpr (hF.1.1.1 W hw x h)) (k := k)
        (F := F) (by simp [hempty])
      exact ⟨D,fun _ => hd⟩
    · exact ⟨∅,fun hx => (h hx).elim⟩
  choose B hB using data
  refine transversal_pair_budget_at_820 (W := W) hn hF
    (fun _ h => admissible_members_meet hF h hw) B
    (fun x hx => ⟨(hB x hx).1,(hB x hx).2.1⟩) ?_
  have ht := sum_le_sum (s := W) (fun x hx => (hB x hx).2.2)
  simpa only [sum_const,smul_eq_mul] using ht.trans
    (show (∑ _ ∈ W, k) ≤ 36 by simpa using hbudget)

/-- In a counterexample every row of size at most six contains a common site. -/
theorem short_core_six_nonempty_at_820 {n : ℕ} {F : Finset (Finset ℕ)}
    (hn : 820 ≤ n) (hF : Admissible n F) (hlarge : n.choose 2+1 < F.card) :
    (shortCore n F 6).Nonempty := by
  apply nonempty_iff_ne_empty.mpr
  intro he
  obtain ⟨W,hW,_,hw⟩ := shortCore_contact (n := n) (F := F) (k := 6)
    (x := 1) (mem_Icc.mpr ⟨le_rfl,by omega⟩) (by simp [he])
  exact (not_le_of_gt hlarge) (small_member_empty_core_at_820 hn hF hW he (by omega))

/-- A singleton H₃ forces every omitter of its site to exceed five percent of the board. -/
theorem singleton_core_omitter_lower_at_820 {n c : ℕ} {F : Finset (Finset ℕ)}
    (hn : 820 ≤ n) (hF : Admissible n F) (hlarge : n.choose 2+1 < F.card)
    (hcore : shortCore n F 3 = {c}) {B : Finset ℕ} (hB : B ∈ F) (hcB : c ∉ B) :
    n < 20*B.card := by
  have hc := mem_shortCore.mp (show c ∈ shortCore n F 3 by simp [hcore])
  let x := if c = 1 then 2 else 1
  have hx : x ∈ Icc 1 n := by
    unfold x
    split <;> exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hxc : x ≠ c := by unfold x; split <;> omega
  obtain ⟨W,hW,_,hw⟩ := shortCore_contact (F := F) (k := 3) hx (by simp [hcore,hxc])
  by_contra! h
  apply (not_le_of_gt hlarge)
  refine singleton_short_core_chain_at_820 hn hF hc.1 hW hw (hc.2 W hW hw) ?_
    (fun A hA hs => hc.2 A hA (by omega)) hB hcB h
  intro y hy
  obtain ⟨hne,hyW⟩ := mem_erase.mp hy
  obtain ⟨D,hD,hmiss,hsize⟩ := shortCore_contact (F := F) (k := 3)
    (mem_Icc.mpr (hF.1.1.1 W hW y hyW)) (by simp [hcore,hne])
  exact ⟨D,hD,hsize,hc.2 D hD hsize,hmiss⟩

/-- Restrictions on the first singleton and first empty core in any counterexample.
The shortest omitter at the last surviving site realizes the upper threshold. -/
theorem counterexample_core_thresholds {n : ℕ} {F : Finset (Finset ℕ)}
    (hn : 820 ≤ n) (hF : Admissible n F) (hlarge : n.choose 2+1 < F.card) :
    ∃ r s c : ℕ, r ≤ s ∧ 6 < s ∧ s+(3*n+2)/10 < n ∧
      (shortCore n F r).card ≤ 1 ∧ (∀ j < r, 1 < (shortCore n F j).card) ∧
      shortCore n F s = ∅ ∧ c ∈ shortCore n F (s-1) ∧
      (∃ B ∈ F, c ∉ B ∧ B.card = s) ∧ (∀ A ∈ F, 36 < A.card*s) ∧
      (r ≤ 3 → n < 20*s) := by
  obtain ⟨r,s,hrs,_,hr,hs,hfirst,hlast⟩ := exists_first_short_thresholds hF
  have hsix := short_core_six_nonempty_at_820 hn hF hlarge
  have hs6 : 6 < s := by
    by_contra! h
    obtain ⟨x,hx⟩ := hsix
    have hx' := shortCore_antitone h hx
    simp [hs] at hx'
  obtain ⟨c,hc⟩ := hlast (s-1) (by omega)
  obtain ⟨⟨B,hB,hcB,hsize⟩,hmin⟩ := first_empty_contact_exact (by omega) hs hc
  have hu : s+(3*n+2)/10 < n := by
    by_contra! h
    apply (not_le_of_gt hlarge)
    apply large_avoiders_no_counterexample_at_820 hn hF (mem_shortCore.mp hc).1
    intro A hA ha
    have := hmin A hA ha
    omega
  refine ⟨r,s,c,hrs,hs6,hu,hr,hfirst,hs,hc,⟨B,hB,hcB,hsize⟩,?_,?_⟩
  · intro A hA
    by_contra! h
    exact (not_le_of_gt hlarge) (small_member_empty_core_at_820 hn hF hA hs h)
  · intro h3
    have hc3 : c ∈ shortCore n F 3 := shortCore_antitone (by omega : 3 ≤ s-1) hc
    have hle := (card_le_card (shortCore_antitone (n := n) (F := F) h3)).trans hr
    have he : shortCore n F 3 = {c} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr hc3) (by simpa using hle)).symm
    rw [← hsize]
    exact singleton_core_omitter_lower_at_820 hn hF hlarge he hB hcB

#print axioms counterexample_core_thresholds
#print axioms transversal_pair_budget_at_820
#print axioms short_core_six_nonempty_at_820
#print axioms singleton_core_omitter_lower_at_820

end Erdos272.Nonstarred.Cutoff820
