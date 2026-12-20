import Nonstarred.Cutoff820.CoreThreshold.Savings
import Nonstarred.Cutoff820.LargeExclusiveSplit

namespace Erdos272.Nonstarred.Cutoff820
open Finset

private theorem twice_large_choose (a : ℕ) :
    2 * (a.choose 2 : ℝ) = (a : ℝ) * (a - 1) := by
  cases a with
  | zero => simp
  | succ a =>
      have h := Nat.succ_mul_choose_eq a 1
      rw [Nat.choose_one_right] at h
      have h' := congrArg (fun x : ℕ => (x : ℝ)) h
      push_cast at h'
      simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
      simp only [Nat.succ_eq_add_one] at h'
      nlinarith only [h']

theorem uniform_exception {n c : ℕ} (hn : 820 ≤ n) (hc : c ∈ Icc 1 n) :
    ((exceptionSlots n c n).card : ℝ) ≤ 9/500*(n : ℝ)^2 := by
  by_cases h : 1350 ≤ n
  · linarith only [exception_slots_at_1350 h hc,sq_nonneg (n : ℝ)]
  have he : ((exceptionSlots n c n).card : ℝ) ≤ reducedExceptionBound n := by
    exact_mod_cast (exception_slots_floor_bound hc).trans (floor_exception_le_reduced (by omega))
  have h0 : (0 : ℝ) ≤ n := by positivity
  have h1 : (820 : ℝ) ≤ n := by exact_mod_cast hn
  linarith only [he,half_exception_bound hn,mul_le_mul_of_nonneg_right (log_half_at_820 hn) h0,
    mul_le_mul_of_nonneg_right h1 h0,h0]

/-- Uniform quadratic first-contact estimate for any chosen omitter. -/
theorem uniform_rooted {n c : ℕ} {F S : Finset (Finset ℕ)} {B : Finset ℕ}
    (hn : 820 ≤ n) (hc : c ∈ Icc 1 n) (hF : Admissible n F)
    (hS : S ⊆ rootedMembers (crookedMembers F) c) (hb : B ∈ F) (hbc : c ∉ B) :
    (S.card : ℝ) ≤ ((n : ℝ)-1)*B.card - (B.card : ℝ)^2/2 + 9/500*(n : ℝ)^2 := by
  classical
  have h := rooted_exact_slots hF hc hS hb hbc (fun _ ha =>
    admissible_members_meet hF (mem_filter.mp (mem_filter.mp (hS ha)).1).1 hb)
  have hsub : B ⊆ (Icc 1 n).erase c :=
    fun x hx => mem_erase.mpr ⟨fun he => hbc (he ▸ hx),mem_Icc.mpr (hF.1.1.1 B hb x hx)⟩
  have hsize := card_le_card hsub
  rw [card_erase_of_mem hc,Nat.card_Icc,Nat.add_sub_cancel] at hsize
  have h1 := twice_large_choose (n-1-B.card)
  have h2 := twice_large_choose (n-1)
  rw [Nat.cast_sub hsize,Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one] at h1
  rw [Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one] at h2
  have hh := Nat.cast_le (α := ℝ) |>.mpr h
  rw [Nat.cast_add,Nat.cast_add] at hh
  linarith only [hh,h1,h2,uniform_exception hn hc,Nat.cast_nonneg (α := ℝ) B.card]

theorem nonunit_slots {n : ℕ} {F S : Finset (Finset ℕ)}
    (hn : 820 ≤ n) (hF : Admissible n F) (hs : S ⊆ F)
    (hS : ∀ A ∈ S, 3 ≤ A.card ∧ NonemptyAP A ∧ ¬ APWithStep A 1) :
    S.card + ((n+1)^2/4-3) ≤ genuineStock n := by
  classical
  let save (d : ℕ) := if d = 1 then (n+1)^2/4-3 else 0
  have h := genuine_ap_stock_bound_with_savings (saving := save) hF hs
    (fun A ha => ⟨(hS A ha).1,(hS A ha).2.1⟩) (by
      intro d hd T ht hT
      by_cases he : d = 1
      · subst d
        have ht0 : T = ∅ := not_nonempty_iff_eq_empty.mp (by
          rintro ⟨A,ha⟩
          exact (hS A (ht ha)).2.2 (hT A ha).2)
        simp [ht0,save,show n-1+2=n+1 by omega]
      · simpa [save,he] using fixed_step_genuine_stock hF (ht.trans hs) (mem_Icc.mp hd).1 hT)
  have hm : 1 ∈ Icc 1 ((n-1)/2) := mem_Icc.mpr ⟨le_rfl,by omega⟩
  simpa [save,hm] using h

theorem uniform_nonunit {n : ℕ} {F S : Finset (Finset ℕ)}
    (hn : 820 ≤ n) (hF : Admissible n F) (hs : S ⊆ F)
    (hS : ∀ A ∈ S, 3 ≤ A.card ∧ NonemptyAP A ∧ ¬ APWithStep A 1) :
    (S.card : ℝ) ≤ 167/1000*(n : ℝ)^2 := by
  have h := nonunit_slots hn hF hs hS
  have h' : 4*S.card + (n+1)^2 ≤ 4*genuineStock n + 15 := by omega
  have hR : 4*(S.card : ℝ) + ((n : ℝ)+1)^2 ≤ 4*genuineStock n + 15 := by exact_mod_cast h'
  have h0 : (0 : ℝ) ≤ n := by positivity
  have h1 : (820 : ℝ) ≤ n := by exact_mod_cast hn
  linarith only [hR,sharp_stock_bound hn,mul_le_mul_of_nonneg_right (log_half_at_820 hn) h0,
    mul_le_mul_of_nonneg_right h1 h0,h1]

#print axioms uniform_rooted
#print axioms uniform_nonunit
end Erdos272.Nonstarred.Cutoff820
