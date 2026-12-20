import Nonstarred.Cutoff820.LargeOmitter.Cover
import Nonstarred.Cutoff820.CoreThreshold.Savings
import Nonstarred.Cutoff820.ShortCore820.ReducedException

namespace Erdos272.Nonstarred.Cutoff820
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem reduced_820 : reducedExceptionBound 820 = 11010 := by
  unfold reducedExceptionBound
  simp only [finite_sum_icc_as_list]
  decide +kernel

private theorem square_slots (d : ℕ) : d*d ≤ 2*d.choose 2 + d + 1 := by
  rw [Nat.choose_two_right]
  cases d with
  | zero => decide
  | succ k =>
    change (k+1)*(k+1) ≤ 2*((k+1)*k/2) + (k+1)+1
    rw [show (k+1)*(k+1) = (k+1)*k + (k+1) by ring]
    omega

/-- Twice the first-contact allowance, with the verified exception budget.
No minimality of the omitter is required. -/
theorem rooted_820 {c : ℕ} {F S : Finset (Finset ℕ)} {B : Finset ℕ}
    (hc : c ∈ Icc 1 820) (hF : Admissible 820 F)
    (hS : S ⊆ rootedMembers (crookedMembers F) c) (hb : B ∈ F) (hbc : c ∉ B) :
    2*S.card + B.card*B.card ≤ 1638*B.card + 22020 := by
  classical
  have h := rooted_exact_slots hF hc hS hb hbc (fun _ ha =>
    admissible_members_meet hF (mem_filter.mp (mem_filter.mp (hS ha)).1).1 hb)
  have he := (exception_slots_floor_bound hc).trans (floor_exception_le_reduced (by decide))
  rw [reduced_820] at he
  change S.card + (819-B.card).choose 2 ≤ Nat.choose 819 2 + _ at h
  rw [show Nat.choose 819 2 = 334971 by rw [Nat.choose_two_right]] at h
  have hsub : B ⊆ (Icc 1 820).erase c :=
    fun x hx => mem_erase.mpr ⟨fun he => hbc (he ▸ hx),mem_Icc.mpr (hF.1.1.1 B hb x hx)⟩
  have hsize := card_le_card hsub
  rw [card_erase_of_mem hc,Nat.card_Icc] at hsize
  by_cases hz : B.card = 0
  · rw [hz] at h ⊢
    norm_num [Nat.choose_two_right] at h
    omega
  let d := 819-B.card
  have hd : d + B.card = 819 := by unfold d; omega
  have hsq : d*d + 1638*B.card = 819*819 + B.card*B.card := by
    calc
      _ = d*d + 2*(d+B.card)*B.card := by rw [hd]
      _ = (d+B.card)*(d+B.card) + B.card*B.card := by ring
      _ = _ := by rw [hd]
  have hs := square_slots d
  change S.card + d.choose 2 ≤ _ at h
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem nonunit_820 {F S : Finset (Finset ℕ)}
    (hF : Admissible 820 F) (hs : S ⊆ F)
    (hS : ∀ A ∈ S, 3 ≤ A.card ∧ NonemptyAP A ∧ ¬ APWithStep A 1) :
    S.card ≤ 110328 := by
  classical
  let save (d : ℕ) := if d = 1 then 168507 else 0
  have h := genuine_ap_stock_bound_with_savings (saving := save) hF hs
    (fun A ha => ⟨(hS A ha).1,(hS A ha).2.1⟩) (by
      intro d hd T ht hT
      by_cases he : d = 1
      · subst d
        have ht0 : T = ∅ := not_nonempty_iff_eq_empty.mp (by
          rintro ⟨A,ha⟩
          exact (hS A (ht ha)).2.2 (hT A ha).2)
        rw [ht0,card_empty]
        simp [save]
      · simpa [save,he] using fixed_step_genuine_stock hF (ht.trans hs) (mem_Icc.mp hd).1 hT)
  have hsum : (∑ d ∈ Icc 1 ((820-1)/2), save d) = 168507 := by
    simp [save]
  have hv : genuineStock 820 = 278835 := by
    unfold genuineStock
    simp only [finite_sum_icc_as_list]
    decide +kernel
  omega

#print axioms nonunit_820
#print axioms rooted_820
end Erdos272.Nonstarred.Cutoff820
