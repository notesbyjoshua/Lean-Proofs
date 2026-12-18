import Nonstarred.Cutoff820.DivisorBudget.FixedPair
import Nonstarred.Cutoff820.ShortCore820.ScalarCounting

namespace Erdos272.Nonstarred.Cutoff820

open Finset

/-- A fixed pair costs at most 11n/6 crooked members, for arbitrary gap. -/
theorem crooked_fixed_pair_scaled {n x y : ℕ} {F S : Finset (Finset ℕ)}
    (hn : 820 ≤ n) (hF : Admissible n F) (hS : S ⊆ crookedMembers F)
    (hxy : x ≠ y) (hpair : ∀ A ∈ S, x ∈ A ∧ y ∈ A) :
    6*S.card ≤ 11*n := by
  classical
  have hSF : S ⊆ F := hS.trans (filter_subset _ _)
  have hU A (hA : A ∈ S) : A ⊆ Icc 1 n :=
    fun z hz => mem_Icc.mpr (hF.1.1.1 A (hSF hA) z hz)
  by_cases hne : S.Nonempty
  · obtain ⟨A,hA⟩ := hne
    have ordered {u v : ℕ} (huv : u < v) (h : ∀ C ∈ S, u ∈ C ∧ v ∈ C) :
        6*S.card ≤ 11*n := by
      have hu := hU A hA (h A hA).1
      have hv := hU A hA (h A hA).2
      have hc := fixed_pair_chain_budget hF hSF huv hu hv hU h
        (fun C hC => (mem_filter.mp (hS hC)).2)
      rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
      have hgap : v-u ≤ n := (Nat.sub_le _ _).trans (mem_Icc.mp hv).2
      have hsq := (divisor_chains_square (v-u)).trans (Nat.mul_le_mul_left 140 hgap)
      have hlin : 12*divisorChains (v-u) ≤ 5*n := by
        apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
        nlinarith only [hsq,Nat.mul_le_mul_left n hn,Nat.zero_le n]
      omega
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ordered h hpair
    · exact ordered h (fun C hC => (hpair C hC).symm)
  · simp [not_nonempty_iff_eq_empty.mp hne]

/-- Cover each crooked omitter by a leaf of W and a different leaf
of that site's short omitter. Each layer has at most two choices. -/
theorem crooked_short_omitters_scaled {n c : ℕ} {F Y : Finset (Finset ℕ)}
    {W : Finset ℕ} (hn : 820 ≤ n) (hF : Admissible n F)
    (hWF : W ∈ F) (hW : W.card ≤ 3) (hcW : c ∈ W)
    (hshort : ∀ x ∈ W.erase c, ∃ D ∈ F, D.card ≤ 3 ∧ c ∈ D ∧ x ∉ D)
    (hY : Y ⊆ crookedMembers F) (havoid : ∀ A ∈ Y, c ∉ A) :
    6*Y.card ≤ 44*n := by
  classical
  have hYF : Y ⊆ F := hY.trans (filter_subset _ _)
  have charge (T : Finset (Finset ℕ)) (hT : T ⊆ Y) (D : Finset ℕ)
      (hD : D ∈ F) (hs : D.card ≤ 3) (hcD : c ∈ D) (k : ℕ)
      (hlocal : ∀ x ∈ D.erase c, 6*(rootedMembers T x).card ≤ k) :
      6*T.card ≤ 2*k := by
    have hsub : T ⊆ (D.erase c).biUnion (rootedMembers T) := by
      intro A hA
      obtain ⟨x,hx⟩ := admissible_members_meet hF (hYF (hT hA)) hD
      obtain ⟨hxA,hxD⟩ := mem_inter.mp hx
      exact mem_biUnion.mpr ⟨x,mem_erase.mpr
        ⟨fun he => havoid A (hT hA) (he ▸ hxA),hxD⟩,mem_filter.mpr ⟨hA,hxA⟩⟩
    have hb := Nat.mul_le_mul_left 6 ((card_le_card hsub).trans card_biUnion_le)
    rw [mul_sum] at hb
    have ht := hb.trans (sum_le_sum hlocal)
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_erase_of_mem hcD] at ht
    exact ht.trans (Nat.mul_le_mul_right k (by omega))
  have hlocal x (hx : x ∈ W.erase c) : 6*(rootedMembers Y x).card ≤ 2*(11*n) := by
    obtain ⟨D,hD,hs,hcD,hxD⟩ := hshort x hx
    refine charge _ (filter_subset _ _) D hD hs hcD (11*n) ?_
    intro y hy
    apply crooked_fixed_pair_scaled (x := x) (y := y) hn hF
      ((filter_subset _ _).trans ((filter_subset _ _).trans hY))
      (fun he => hxD (he.symm ▸ (mem_erase.mp hy).2))
    intro A hA
    exact ⟨(mem_filter.mp (mem_filter.mp hA).1).2,(mem_filter.mp hA).2⟩
  exact (charge Y (Subset.refl _) W hWF hW hcW _ hlocal).trans_eq (by ring)

/-- The central omitter pays for all pairs, and the four leaf pairs
pay for the crooked omitters. No arithmetic restriction on a gap is needed. -/
theorem singleton_short_core_chain_at_820 {n c : ℕ}
    {F : Finset (Finset ℕ)} {W B : Finset ℕ} (hn : 820 ≤ n)
    (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hWF : W ∈ F) (hW : W.card ≤ 3) (hcW : c ∈ W)
    (hshort : ∀ x ∈ W.erase c, ∃ D ∈ F, D.card ≤ 3 ∧ c ∈ D ∧ x ∉ D)
    (hpair : ∀ A ∈ F, A.card = 2 → c ∈ A)
    (hBF : B ∈ F) (hcB : c ∉ B) (hB : 20*B.card ≤ n) :
    F.card ≤ n.choose 2+1 := by
  classical
  let K := crookedMembers F
  let X := rootedMembers K c
  let Y := K \ X
  let P := (F \ K).filter (fun A => 3 ≤ A.card)
  let J := (F \ K).filter (fun A => ¬ 3 ≤ A.card)
  have hKF : K ⊆ F := filter_subset _ _
  have hXK : X ⊆ K := filter_subset _ _
  have hYK : Y ⊆ K := sdiff_subset
  have hx := crooked_rows_hit_budget_48_at_820 hn hF hc (S := X)
    (fun _ h => h) hcB (fun _ h => admissible_members_meet hF (hKF (hXK h)) hBF)
  have hyN := crooked_short_omitters_scaled hn hF hWF hW hcW hshort hYK
    (fun A hA h => (mem_sdiff.mp hA).2 (mem_filter.mpr ⟨hYK hA,h⟩))
  have hy : 6*(Y.card : ℝ) ≤ 44*n := by exact_mod_cast hyN
  have hP := genuine_ap_stock_bound hF (S := P) ((filter_subset _ _).trans sdiff_subset)
    (fun A hA => ⟨(mem_filter.mp hA).2,Classical.byContradiction (fun he =>
      (mem_sdiff.mp (mem_filter.mp hA).1).2
        (mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hA).1).1,he⟩))⟩)
  have hJF : J ⊆ F := (filter_subset _ _).trans sdiff_subset
  have hJ := rooted_pairs_paid_by_omitter hF hJF hBF hcB (by
    intro A hA
    have h := rooted_card_ge_two hF (hJF hA)
    have hcontra := (mem_filter.mp hA).2
    have he : A.card = 2 := by omega
    exact ⟨hpair A (hJF hA) he,he⟩)
  have hsplit₁ : P.card+J.card = (F \ K).card := filter_card_add_filter_neg_card_eq_card _
  have hsplit₂ : (F \ K).card+K.card=F.card := card_sdiff_add_card_eq_card hKF
  have hsplit₃ : Y.card+X.card=K.card := card_sdiff_add_card_eq_card hXK
  have hsum : (F.card : ℝ) ≤ genuineStock n+(B.card : ℝ)+Y.card+X.card := by
    exact_mod_cast (show F.card ≤ genuineStock n+B.card+Y.card+X.card by omega)
  have hb : 20*(B.card : ℝ) ≤ n := by exact_mod_cast hB
  have hnR : (820 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hm := mul_le_mul_of_nonneg_right hb hn0
  have hlog := mul_le_mul_of_nonneg_right (log_half_at_820 hn) hn0
  have hg := genuine_stock_log_bound (show 3 ≤ n by omega)
  have hquad := mul_nonneg hn0 (show 0 ≤ (n : ℝ)-820 by linarith)
  have hR : 2*(F.card : ℝ) ≤ (n : ℝ)*((n : ℝ)-1)+2 := by
    linarith only [hsum,hx,hy,hb,hm,hlog,hg,hquad,hnR]
  have hsub : ((n-1 : ℕ) : ℝ) = (n : ℝ)-1 := by
    rw [Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one]
  rw [← hsub] at hR
  have hNat : 2*F.card ≤ n*(n-1)+2 := by exact_mod_cast hR
  rw [Nat.choose_two_right]
  omega

theorem singleton_short_core_sqrt_at_820 {n c : ℕ}
    {F : Finset (Finset ℕ)} {W B : Finset ℕ} (hn : 820 ≤ n)
    (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hWF : W ∈ F) (hW : W.card ≤ 3) (hcW : c ∈ W)
    (hshort : ∀ x ∈ W.erase c, ∃ D ∈ F, D.card ≤ 3 ∧ c ∈ D ∧ x ∉ D)
    (hpair : ∀ A ∈ F, A.card = 2 → c ∈ A)
    (hBF : B ∈ F) (hcB : c ∉ B) (hB : 400*B.card^2 ≤ 729*n) :
    F.card ≤ n.choose 2+1 := by
  apply singleton_short_core_chain_at_820 hn hF hc hWF hW hcW hshort hpair hBF hcB
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  nlinarith only [hB,Nat.mul_le_mul_left n hn,Nat.zero_le n]

#print axioms crooked_fixed_pair_scaled
#print axioms crooked_short_omitters_scaled
#print axioms singleton_short_core_chain_at_820
#print axioms singleton_short_core_sqrt_at_820

end Erdos272.Nonstarred.Cutoff820
