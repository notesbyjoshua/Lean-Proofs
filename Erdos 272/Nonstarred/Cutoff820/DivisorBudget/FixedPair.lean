import Nonstarred.Cutoff820.DivisorBudget.TripleDivisor
import Nonstarred.Cutoff820.ExteriorWitnesses

namespace Erdos272.Nonstarred.Cutoff820

open Finset

/-- The nondefective, gcd-closed class has at most one owner for each
side and each chain of divisors of the gap. -/
theorem exterior_chain_bound {n u v : ℕ} {F S : Finset (Finset ℕ)}
    (hF : Admissible n F) (hSF : S ⊆ F) (huv : u < v)
    (hpair : ∀ A ∈ S, u ∈ A ∧ v ∈ A) (hNA : ∀ A ∈ S, ¬ NonemptyAP A)
    (hno : ∀ A ∈ S, ¬ PairHasDefect A u v)
    (hclosed : ∀ A ∈ S, RunsGcdClosed A u v) :
    S.card ≤ 2*divisorChains (v-u) := by
  classical
  have data A : ∃ d z, A ∈ S → ExteriorWitness A u v d z := by
    by_cases h : A ∈ S
    · obtain ⟨d,z,hw⟩ := gcd_closed_exterior_witness huv (hpair A h).1
        (hpair A h).2 (hNA A h) (hno A h) (hclosed A h)
      exact ⟨d,z,fun _ => hw⟩
    · exact ⟨0,0,fun ha => (h ha).elim⟩
  choose d z hw using data
  let g A := (v-u).gcd (offsetMagnitude u (z A))
  let slots := (v-u).divisors.sigma (fun g => g.divisors)
  have hcount : S.card ≤ ((univ : Finset Bool) ×ˢ slots).card := by
    apply card_le_card_of_injOn (fun A => (decide (z A < u), (⟨g A,d A⟩ : Σ _ : ℕ, ℕ)))
    · intro A hA
      have ha := hw A hA
      have hpos : 0 < g A := ha.step_pos.trans ha.gcd_gt
      exact mem_product.mpr ⟨mem_univ _,mem_sigma.mpr
        ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,by omega⟩,
          Nat.mem_divisors.mpr ⟨Nat.dvd_gcd ha.step_dvd ha.offset_dvd,hpos.ne'⟩⟩⟩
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
  simpa only [card_product,card_univ,Fintype.card_bool,slots,card_sigma,divisorChains] using hcount

theorem fixed_pair_chain_budget {n u v : ℕ} {U : Finset ℕ}
    {F S : Finset (Finset ℕ)} (hF : Admissible n F) (hSF : S ⊆ F)
    (huv : u < v) (hu : u ∈ U) (hv : v ∈ U)
    (hU : ∀ A ∈ S, A ⊆ U) (hpair : ∀ A ∈ S, u ∈ A ∧ v ∈ A)
    (hNA : ∀ A ∈ S, ¬ NonemptyAP A) :
    S.card ≤ U.card-2 + 2*divisorChains (v-u) := by
  classical
  let T := S.filter (fun A => ¬ PairHasDefect A u v ∧ RunsGcdClosed A u v)
  have hT : T ⊆ S := filter_subset _ _
  have ht := exterior_chain_bound hF (hT.trans hSF) huv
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

#print axioms fixed_pair_chain_budget

end Erdos272.Nonstarred.Cutoff820
