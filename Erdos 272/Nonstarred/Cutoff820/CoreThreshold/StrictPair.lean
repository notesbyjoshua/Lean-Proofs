import Nonstarred.Cutoff820.DivisorBudget.FixedPair
import Nonstarred.Cutoff820.CoreThreshold.WideScalar

namespace Erdos272.Nonstarred.Cutoff820
open Finset

/-- On either side of the anchors a witness with gcd g requires at
least g sites outside the gap, and its run step is a proper divisor. -/
def strictChains (n m : ℕ) :=
  ∑ g ∈ m.divisors, if g+m < n then (g.divisors.erase g).card else 0

private theorem sum_tally (f : ℕ → ℕ) (m : ℕ) :
    (∑ d ∈ Ico 1 (m+1), f d) = tally f m := by
  induction m with
  | zero => simp [tally]
  | succ k ih =>
    rw [sum_Ico_succ_top (show 1 ≤ k+1 by omega),ih,tally]

private theorem divisor_sum_tally (m : ℕ) (f : ℕ → ℕ) :
    (∑ g ∈ m.divisors, f g) =
      tally (fun g => if m % g = 0 then f g else 0) m := by
  rw [Nat.divisors,sum_filter,← sum_tally]
  simp only [Nat.dvd_iff_mod_eq_zero]

private theorem chains_le_tally {n m N : ℕ} (hn : n ≤ N) :
    strictChains n m ≤ tally
      (fun g => if m % g = 0 then if g+m < N then strictTau g else 0 else 0) m := by
  have ht (g : ℕ) (hg : g ∈ m.divisors) : (g.divisors.erase g).card = strictTau g := by
    have hpos := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hg).1
      (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hg).2)
    rw [card_erase_of_mem (Nat.mem_divisors.mpr ⟨dvd_refl g,hpos.ne'⟩),
      card_eq_sum_ones,divisor_sum_tally]
    rfl
  rw [← divisor_sum_tally m (fun g => if g+m < N then strictTau g else 0)]
  apply sum_le_sum
  intro g hg
  rw [ht g hg]
  split_ifs <;> omega

theorem strictChains_bound {n m : ℕ} (hn : n ≤ 900) (hm : m < n) :
    strictChains n m ≤ 156 := by
  exact (chains_le_tally hn).trans (strictSum_bound (hm.trans_le hn))

theorem wideChains_bound {n m : ℕ} (hn : n ≤ 1080) (hm : m < n) :
    strictChains n m ≤ 188 := by
  exact (chains_le_tally hn).trans (wideSum_bound (hm.trans_le hn))

theorem exterior_strict_bound {n u v : ℕ} {F S : Finset (Finset ℕ)}
    (hF : Admissible n F) (hSF : S ⊆ F) (huv : u < v)
    (hpair : ∀ A ∈ S, u ∈ A ∧ v ∈ A) (hNA : ∀ A ∈ S, ¬ NonemptyAP A)
    (hno : ∀ A ∈ S, ¬ PairHasDefect A u v)
    (hclosed : ∀ A ∈ S, RunsGcdClosed A u v) :
    S.card ≤ 2*strictChains n (v-u) := by
  classical
  have data A : ∃ d z, A ∈ S → ExteriorWitness A u v d z := by
    by_cases h : A ∈ S
    · obtain ⟨d,z,hw⟩ := gcd_closed_exterior_witness huv (hpair A h).1
        (hpair A h).2 (hNA A h) (hno A h) (hclosed A h)
      exact ⟨d,z,fun _ => hw⟩
    · exact ⟨0,0,fun ha => (h ha).elim⟩
  choose d z hw using data
  let g A := (v-u).gcd (offsetMagnitude u (z A))
  let slots := (v-u).divisors.sigma (fun g => if g+(v-u) < n then g.divisors.erase g else ∅)
  have hcount : S.card ≤ ((univ : Finset Bool) ×ˢ slots).card := by
    apply card_le_card_of_injOn (fun A => (decide (z A < u), (⟨g A,d A⟩ : Σ _ : ℕ, ℕ)))
    · intro A hA
      have ha := hw A hA
      have hpos : 0 < g A := ha.step_pos.trans ha.gcd_gt
      have hleft := (hF.1.1.1 A (hSF hA) u (hpair A hA).1).1
      have hright := (hF.1.1.1 A (hSF hA) v (hpair A hA).2).2
      obtain ⟨hz₁,hz₂⟩ := hF.1.1.1 A (hSF hA) (z A) ha.site_mem
      have hoff : g A ∣ offsetMagnitude u (z A) := Nat.gcd_dvd_right _ _
      have hfit : g A+(v-u) < n := by
        rcases ha.outside with hl | hr
        · rw [left_offset hl.le] at hoff
          have := Nat.le_of_dvd (by omega : 0 < u-z A) hoff
          omega
        · rw [right_offset (huv.trans hr).le] at hoff
          have hd : g A ∣ z A-v := by
            rw [show z A-v = (z A-u)-(v-u) by omega]
            exact Nat.dvd_sub hoff (Nat.gcd_dvd_left _ _)
          have := Nat.le_of_dvd (by omega : 0 < z A-v) hd
          omega
      refine mem_product.mpr ⟨mem_univ _,mem_sigma.mpr
        ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,by omega⟩,?_⟩⟩
      simp only [if_pos hfit]
      exact mem_erase.mpr ⟨ha.gcd_gt.ne,Nat.mem_divisors.mpr
        ⟨Nat.dvd_gcd ha.step_dvd ha.offset_dvd,hpos.ne'⟩⟩
    · intro A hA B hB he
      have hd : d A = d B := congrArg (fun w => w.2.2) he
      have hg : g A = g B := congrArg (fun w => w.2.1) he
      have hs : z A < u ↔ z B < u := by
        simpa only [decide_eq_decide] using congrArg Prod.fst he
      have hb := hw B hB
      rw [← hd] at hb
      exact same_side_same_gcd_exterior_private hF (hSF hA) (hSF hB) huv
        (hpair A hA).1 (hpair A hA).2 (hpair B hB).1 (hpair B hB).2
        (hno A hA) (hno B hB) (hw A hA) hb hs hg
  simpa only [card_product,card_univ,Fintype.card_bool,slots,card_sigma,
    strictChains,apply_ite Finset.card,card_empty] using hcount

theorem fixed_pair_strict_budget {n u v : ℕ} {U : Finset ℕ}
    {F S : Finset (Finset ℕ)} (hF : Admissible n F) (hSF : S ⊆ F)
    (huv : u < v) (hu : u ∈ U) (hv : v ∈ U)
    (hU : ∀ A ∈ S, A ⊆ U) (hpair : ∀ A ∈ S, u ∈ A ∧ v ∈ A)
    (hNA : ∀ A ∈ S, ¬ NonemptyAP A) :
    S.card ≤ U.card-2 + 2*strictChains n (v-u) := by
  classical
  let T := S.filter (fun A => ¬ PairHasDefect A u v ∧ RunsGcdClosed A u v)
  have hT : T ⊆ S := filter_subset _ _
  have ht := exterior_strict_bound hF (hT.trans hSF) huv
    (fun A h => hpair A (hT h)) (fun A h => hNA A (hT h))
    (fun _ h => (mem_filter.mp h).2.1) (fun _ h => (mem_filter.mp h).2.2)
  have hR : S \ T ⊆ S := sdiff_subset
  have hr := fixed_pair_board_bound_of_incomparable_runs hF (hR.trans hSF) huv hu hv
    (fun A h => hU A (hR h)) (fun A h => hpair A (hR h)) (by
      intro A hA hno
      have h : ¬ RunsGcdClosed A u v :=
        fun hc => (mem_sdiff.mp hA).2 (mem_filter.mpr ⟨hR hA,hno,hc⟩)
      unfold RunsGcdClosed at h
      push_neg at h
      exact h)
  exact (card_sdiff_add_card_eq_card hT).symm.le.trans (Nat.add_le_add hr ht)

private theorem pair_cost_of_chains {M n x y : ℕ} {F S : Finset (Finset ℕ)}
    (hchains : ∀ {m}, m < n → strictChains n m ≤ M) (hF : Admissible n F) (hS : S ⊆ crookedMembers F)
    (hxy : x ≠ y) (hpair : ∀ A ∈ S, x ∈ A ∧ y ∈ A) :
    6*S.card ≤ 6*(n+(2*M-2)) := by
  classical
  have hSF : S ⊆ F := hS.trans (filter_subset _ _)
  have hU A (hA : A ∈ S) : A ⊆ Icc 1 n :=
    fun z hz => mem_Icc.mpr (hF.1.1.1 A (hSF hA) z hz)
  by_cases hne : S.Nonempty
  · obtain ⟨A,hA⟩ := hne
    have ordered {u v : ℕ} (huv : u < v) (h : ∀ C ∈ S, u ∈ C ∧ v ∈ C) :
        6*S.card ≤ 6*(n+(2*M-2)) := by
      have hu := hU A hA (h A hA).1
      have hv := hU A hA (h A hA).2
      have hc := fixed_pair_strict_budget hF hSF huv hu hv hU h
        (fun C hC => (mem_filter.mp (hS hC)).2)
      rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
      have hmin := (mem_Icc.mp hu).1
      have hmax := (mem_Icc.mp hv).2
      have hgap : v-u < n := by omega
      have hs := hchains hgap
      omega
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ordered h hpair
    · exact ordered h (fun C hC => (hpair C hC).symm)
  · simp [not_nonempty_iff_eq_empty.mp hne]

theorem strict_pair_cost {n x y : ℕ} {F S : Finset (Finset ℕ)}
    (hn : n ≤ 900) (hF : Admissible n F) (hS : S ⊆ crookedMembers F)
    (hxy : x ≠ y) (hpair : ∀ A ∈ S, x ∈ A ∧ y ∈ A) :
    6*S.card ≤ 6*(n+310) := by
  exact pair_cost_of_chains (M := 156) (fun h => strictChains_bound hn h) hF hS hxy hpair

theorem wide_pair_cost {n x y : ℕ} {F S : Finset (Finset ℕ)}
    (hn : n ≤ 1080) (hF : Admissible n F) (hS : S ⊆ crookedMembers F)
    (hxy : x ≠ y) (hpair : ∀ A ∈ S, x ∈ A ∧ y ∈ A) :
    6*S.card ≤ 6*(n+374) := by
  exact pair_cost_of_chains (M := 188) (fun h => wideChains_bound hn h) hF hS hxy hpair

#print axioms wide_pair_cost
#print axioms strict_pair_cost
#print axioms fixed_pair_strict_budget

end Erdos272.Nonstarred.Cutoff820
