import Nonstarred.Cutoff820.LargeOmitter.Dense

namespace Erdos272.Nonstarred.Cutoff820

open Finset

/-- A fixed pair costs at most 4n/3 crooked members, for arbitrary gap. -/
private theorem pair_at_5300 {n x y : ℕ} {F S : Finset (Finset ℕ)}
    (hn : 5300 ≤ n) (hF : Admissible n F) (hS : S ⊆ crookedMembers F)
    (hxy : x ≠ y) (hpair : ∀ A ∈ S, x ∈ A ∧ y ∈ A) :
    6*S.card ≤ 8*n := by
  classical
  have hSF : S ⊆ F := hS.trans (filter_subset _ _)
  have hU A (hA : A ∈ S) : A ⊆ Icc 1 n :=
    fun z hz => mem_Icc.mpr (hF.1.1.1 A (hSF hA) z hz)
  by_cases hne : S.Nonempty
  · obtain ⟨A,hA⟩ := hne
    have ordered {u v : ℕ} (huv : u < v) (h : ∀ C ∈ S, u ∈ C ∧ v ∈ C) :
        6*S.card ≤ 8*n := by
      have hu := hU A hA (h A hA).1
      have hv := hU A hA (h A hA).2
      have hc := fixed_pair_chain_budget hF hSF huv hu hv hU h
        (fun C hC => (mem_filter.mp (hS hC)).2)
      rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
      have hgap : v-u ≤ n := (Nat.sub_le _ _).trans (mem_Icc.mp hv).2
      have hsq := (divisor_chains_square (v-u)).trans (Nat.mul_le_mul_left 140 hgap)
      have hlin : 12*divisorChains (v-u) ≤ 2*n := by
        apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
        nlinarith only [hsq,Nat.mul_le_mul_left n hn,Nat.zero_le n]
      omega
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ordered h hpair
    · exact ordered h (fun C hC => (hpair C hC).symm)
  · simp [not_nonempty_iff_eq_empty.mp hne]

theorem collapse_budget {n c s : ℕ} {F : Finset (Finset ℕ)} {B W : Finset ℕ}
    (hn : 5300 ≤ n) (hF : Admissible n F) (hc : c ∈ shortCore n F (s-1))
    (hs : 3 ≤ s) (he : shortCore n F s = ∅)
    (hw : W ∈ F) (hws : W.card < s) (hb : B ∈ F) (hbc : c ∉ B) (hbs : B.card ≤ s)
    (hbudget : (5670+8000*(W.card-1))*s ≤ 427*n) :
    F.card ≤ n.choose 2+1 := by
  classical
  have h := mem_shortCore.mp hc
  have hcw := h.2 W hw (by omega)
  have hsmall : 10*B.card ≤ n := by
    rw [add_mul] at hbudget
    omega
  have haux x : ∃ D : Finset ℕ, x ∈ W.erase c → D ∈ F ∧ x ∉ D ∧ D.card ≤ s := by
    by_cases hx : x ∈ W.erase c
    · obtain ⟨D,hd⟩ := shortCore_contact (n := n) (k := s) (F := F)
        (mem_Icc.mpr (hF.1.1.1 W hw x (mem_erase.mp hx).2)) (by simp [he])
      exact ⟨D,fun _ => hd⟩
    · exact ⟨∅,fun ha => (hx ha).elim⟩
  choose D hd using haux
  refine weighted_count_at_cost (cost := (W.card-1)*s*(8*n)) (loss := 0)
    (by omega) hF h.1 (fun A ha h2 => h.2 A ha (by omega)) hb hbc hsmall ?_ ?_ ?_
  · intro Y hy ha
    refine (leaf_pairs_at_cost (cost := 8*n) hF (fun h' => pair_at_5300 hn hF h')
      (fun A hA => admissible_members_meet hF ((hy.trans (filter_subset _ _)) hA) hw)
      D (fun x hx => ⟨(hd x hx).1,(hd x hx).2.1⟩) hy ha).trans ?_
    apply Nat.mul_le_mul_right
    calc
      _ ≤ ∑ _x ∈ W.erase c, s := sum_le_sum (fun x hx =>
        (card_le_card (erase_subset c (D x))).trans (hd x hx).2.2)
      _ = _ := by rw [sum_const,smul_eq_mul,card_erase_of_mem hcw]
  · intro P hp hP
    simpa using genuine_ap_stock_bound hF hp hP
  · have hs' : 427*n ≤ coreAllowance n := by
      unfold coreAllowance
      rw [if_neg (by omega : ¬n < 1350)]
      omega
    linarith only [Nat.mul_le_mul_right n (hbudget.trans hs'),Nat.mul_le_mul_right n hbs]

/-- This includes simultaneous loss of two or three sites at level s. -/
theorem small_collapse {n s c : ℕ} {F : Finset (Finset ℕ)} {B W : Finset ℕ}
    (hn : 5300 ≤ n) (hF : Admissible n F) (hc : c ∈ shortCore n F (s-1))
    (hs : 6 < s) (he : shortCore n F s = ∅)
    (hw : W ∈ F) (hws : W.card ≤ 3) (hb : B ∈ F) (hbc : c ∉ B) (hbs : B.card ≤ s)
    (hsmall : 40*s^2 ≤ 81*n) : F.card ≤ n.choose 2+1 := by
  apply collapse_budget hn hF hc (by omega) he hw (by omega) hb hbc hbs
  have h1 : 21670*s ≤ 427*n := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    nlinarith only [hsmall,Nat.mul_le_mul_left n hn,Nat.zero_le n]
  exact (Nat.mul_le_mul_right s (show 5670+8000*(W.card-1) ≤ 21670 by omega)).trans h1

#print axioms small_collapse
#print axioms collapse_budget
end Erdos272.Nonstarred.Cutoff820
