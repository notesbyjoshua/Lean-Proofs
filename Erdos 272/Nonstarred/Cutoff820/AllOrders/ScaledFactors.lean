import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Scaled
open Finset

/-- For these bounded moduli a composite has a prime factor below 24. -/
def trial (m : ℕ) : ℕ :=
  if 2 ∣ m then 2 else
  if 3 ∣ m then 3 else
  if 5 ∣ m then 5 else
  if 7 ∣ m then 7 else
  if 11 ∣ m then 11 else
  if 13 ∣ m then 13 else
  if 17 ∣ m then 17 else
  if 19 ∣ m then 19 else
  if 23 ∣ m then 23 else
  m

theorem trial_spec {m : ℕ} (hm : 1 < m) (hu : m ≤ 560) :
    (trial m).Prime ∧ trial m ∣ m := by
  unfold trial
  split
  · exact ⟨by decide,by assumption⟩
  split
  · exact ⟨by decide,by assumption⟩
  split
  · exact ⟨by decide,by assumption⟩
  split
  · exact ⟨by decide,by assumption⟩
  split
  · exact ⟨by decide,by assumption⟩
  split
  · exact ⟨by decide,by assumption⟩
  split
  · exact ⟨by decide,by assumption⟩
  split
  · exact ⟨by decide,by assumption⟩
  split
  · exact ⟨by decide,by assumption⟩
  refine ⟨?_,dvd_refl _⟩
  by_contra he
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < m) he
  have hl : m.minFac < 24 := by
    by_contra! ht
    have := Nat.pow_le_pow_left ht 2
    omega
  have hp : ∀ i : Fin 24, i.val.Prime → i.val = 2 ∨ i.val = 3 ∨ i.val = 5 ∨ i.val = 7 ∨ i.val = 11 ∨ i.val = 13 ∨ i.val = 17 ∨ i.val = 19 ∨ i.val = 23 := by
    decide +kernel
  have := hp ⟨_,hl⟩ (Nat.minFac_prime (by omega))
  change m.minFac = 2 ∨ m.minFac = 3 ∨ m.minFac = 5 ∨ m.minFac = 7 ∨ m.minFac = 11 ∨ m.minFac = 13 ∨ m.minFac = 17 ∨ m.minFac = 19 ∨ m.minFac = 23 at this
  have hd := Nat.minFac_dvd m
  rcases this with h|h|h|h|h|h|h|h|h <;> rw [h] at hd <;> contradiction

/-- Compute the distinct factor count and totient together. -/
def data : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0,1)
  | k+1, m =>
    if m ≤ 1 then (0,1) else
    let p := trial m
    let z := m / p
    let w := data k z
    if p ∣ z then (w.1,p*w.2) else (w.1+1,(p-1)*w.2)

def major (t m : ℕ) : ℕ :=
  let w := data 10 m
  5*(t+w.1) - (w.2 + if 2 ∣ m then 10 else 0)

def subtotal (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => subtotal t k + major t (k+2)

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem five : subtotal 5 559 = 704 := by decide +kernel
theorem six : subtotal 6 559 = 995 := by decide +kernel
theorem seven : subtotal 7 559 = 1334 := by decide +kernel

theorem totals : subtotal 5 559 = 704 ∧ subtotal 6 559 = 995 ∧
    subtotal 7 559 = 1334 := ⟨five,six,seven⟩

theorem data_eq (k m : ℕ) (hm : 0 < m) (hu : m ≤ 2^k) (hb : m ≤ 560) :
    data k m = (m.primeFactors.card,m.totient) := by
  induction k generalizing m with
  | zero =>
    rw [pow_zero] at hu
    simp [show m = 1 by omega,data]
  | succ k ih =>
    by_cases h : m ≤ 1
    · simp [show m = 1 by omega,data]
    let p := trial m
    let z := m/p
    have hp : p.Prime := (trial_spec (by omega) hb).1
    have hz : p*z = m := Nat.mul_div_cancel' (trial_spec (by omega) hb).2
    have hz0 : 0 < z := by
      by_contra! e
      rw [Nat.eq_zero_of_le_zero e,mul_zero] at hz
      omega
    have hz' : z ≤ 2^k := by
      have := Nat.mul_le_mul_right z hp.two_le
      rw [pow_succ] at hu
      omega
    have eq : m.primeFactors = insert p z.primeFactors := by
      conv_lhs => rw [← hz,Nat.primeFactors_mul hp.ne_zero hz0.ne',hp.primeFactors]
      ext q; simp
    rw [data,if_neg h]
    change (if p ∣ z then ((data k z).1,p*(data k z).2) else
      ((data k z).1+1,(p-1)*(data k z).2)) = _
    rw [ih z hz0 hz' ((Nat.div_le_self m p).trans hb),eq]
    by_cases hd : p ∣ z
    · have ht := Nat.totient_mul_of_prime_of_dvd hp hd
      rw [hz] at ht
      rw [if_pos hd,ht,insert_eq_of_mem (Nat.mem_primeFactors.mpr ⟨hp,hd,hz0.ne'⟩)]
    have ht := Nat.totient_mul_of_prime_of_not_dvd hp hd
    rw [hz] at ht
    rw [if_neg hd,ht,card_insert_of_not_mem (fun he => hd (Nat.dvd_of_mem_primeFactors he))]

theorem subtotal_eq (t k : ℕ) : subtotal t k = ∑ m ∈ Icc 2 (k+1), major t m := by
  induction k with
  | zero => simp [subtotal]
  | succ k ih =>
    have e : Icc 2 (k+1+1) = insert (k+2) (Icc 2 (k+1)) := by
      ext x
      simp only [mem_Icc,mem_insert]
      omega
    rw [subtotal,ih,e,sum_insert (by simp),add_comm]

#print axioms totals
#print axioms data_eq
end Erdos272.Nonstarred.Cutoff820.AllOrders.Scaled
