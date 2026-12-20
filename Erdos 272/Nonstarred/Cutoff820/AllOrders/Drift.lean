import Nonstarred.Cutoff820.AllOrders.DriftData
import Nonstarred.Cutoff820.AllOrders.PrimitiveBound

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Primitive.Drift
open Finset

def lin (a d : ℕ) : ℚ := (a%d : ℕ) / (d : ℚ)^2
def shift (a : ℕ) := sift (lin a) small 1
def rate := sift density small 1

private theorem scale_raw (a d : ℕ) (ps : List ℕ) (hd : d ∣ 30030)
    (hs : ∀ p ∈ ps, p ∣ 30030) :
    (raw a ps d : ℚ) = den * sift (lin a) ps d := by
  induction ps generalizing d with
  | nil =>
    have hd' : d ≠ 0 := by rintro rfl; norm_num at hd
    have hm : den / (d*d) * (d*d) = den := Nat.div_mul_cancel (Nat.mul_dvd_mul hd hd)
    have h : (↑(den / (d*d)) : ℚ)*((d:ℚ)^2) = den := by
      rw [sq]; exact_mod_cast hm
    rw [raw,sift,lin,Int.cast_natCast,Nat.cast_mul,← mul_div_assoc]
    apply (eq_div_iff (by positivity)).mpr
    rw [mul_assoc,h,mul_comm]
  | cons p ps ih =>
    obtain ⟨hp,hps⟩ := List.forall_mem_cons.mp hs
    rw [raw,sift,Int.cast_sub,ih d hd hps,ih _ (Nat.lcm_dvd hd hp) hps,mul_sub]

theorem shift_bound (a : ℕ) (ha : a ≤ 1599) :
    -(5114/10000) ≤ shift a ∧ shift a ≤ 852/10000 := by
  obtain ⟨h₁,h₂⟩ := bounds a ha
  have e := scale_raw a 1 small (one_dvd _) (by decide)
  have h : (10000 : ℚ)*raw a small 1 ≤ 852*(den : ℚ) := by exact_mod_cast h₁
  have g : -((5114 : ℚ)*den) ≤ 10000*raw a small 1 := by exact_mod_cast h₂
  rw [e] at h g
  unfold shift
  norm_num [den] at h g
  constructor <;> linarith

set_option maxHeartbeats 4000000 in
theorem rate_bound : 309/500 ≤ rate ∧ rate ≤ 6181/10000 := by decide +kernel

def cnt : List ℕ → ℕ
| [] => 1
| _::ps => cnt ps + cnt ps

private theorem expansion (a b : ℕ) (ps : List ℕ) (d : ℕ)
    (hd : 0 < d) (hs : ∀ p ∈ ps, 0 < p) :
    let e := sift (mult a b) ps d - sift density ps d * (a:ℚ)*b +
      sift (lin a) ps d * b + sift (lin b) ps d * a
    (if ps = [] then 0 else -(cnt ps : ℚ)/2) ≤ e ∧ e ≤ (cnt ps : ℚ)/2 + (if ps = [] then 1/2 else 0) := by
  induction ps generalizing d with
  | nil =>
    simp only [cnt,sift,mult,initial_count,density,lin,if_true,Nat.cast_one]
    have ha : (a:ℚ) = ↑(a/d : ℕ)*d + ↑(a%d : ℕ) := by
      exact_mod_cast (show a = a/d*d + a%d by rw [mul_comm,add_comm,Nat.mod_add_div])
    have hb : (b:ℚ) = ↑(b/d : ℕ)*d + ↑(b%d : ℕ) := by
      exact_mod_cast (show b = b/d*d + b%d by rw [mul_comm,add_comm,Nat.mod_add_div])
    have h : (↑(a%d : ℕ):ℚ)*↑(b%d : ℕ) ≤ (d:ℚ)^2 := by
      rw [sq]
      exact_mod_cast Nat.mul_le_mul (Nat.mod_lt a hd).le (Nat.mod_lt b hd).le
    have h₀ : (0:ℚ) < d := by exact_mod_cast hd
    rw [ha,hb]
    constructor <;> field_simp <;>
      first | rw [le_div_iff₀ (sq_pos_of_pos h₀)] | rw [div_le_iff₀ (sq_pos_of_pos h₀)]
    all_goals nlinarith only [h,
      mul_nonneg (Nat.cast_nonneg (α := ℚ) (a%d)) (Nat.cast_nonneg (α := ℚ) (b%d))]
  | cons p ps ih =>
    obtain ⟨hp,hps⟩ := List.forall_mem_cons.mp hs
    have h := ih d hd hps
    have g := ih _ (Nat.lcm_pos hd hp) hps
    simp only [cnt,sift,Nat.cast_add,List.cons_ne_nil,if_false,add_zero]
    dsimp only at h g
    by_cases hh : ps = []
    · simp only [if_true,cnt,hh,Nat.cast_one] at h g ⊢
      constructor <;> linarith
    · rw [if_neg hh,if_neg hh] at h g
      constructor <;> linarith

theorem approximation (a b : ℕ) :
    let e := sift (mult a b) small 1 - rate * (a:ℚ)*b + shift a*b + shift b*a
    (-32 : ℚ) ≤ e ∧ e ≤ 32 := by
  have h := expansion a b small 1 (by decide) (by decide)
  rw [show cnt small = 64 by decide,if_neg (by decide : small ≠ []),if_neg (by decide : small ≠ [])] at h
  unfold rate shift
  dsimp only at h ⊢
  norm_num at h
  exact h

theorem better_box (a b : ℕ) (ha : a ≤ 1599) (hb : b ≤ 1599) :
    3/5*(a:ℚ)*b - 852/10000*((a:ℚ)+b) - 32 ≤ ((box a b).card : ℚ) := by
  have h := (approximation a b).1
  have g := discarded a b
  unfold rate at h
  linarith only [h,g,
    mul_le_mul_of_nonneg_right constants.1 (show (0:ℚ) ≤ (a:ℚ)*b by positivity),
    mul_le_mul_of_nonneg_right (shift_bound a ha).2 (Nat.cast_nonneg (α := ℚ) b),
    mul_le_mul_of_nonneg_right (shift_bound b hb).2 (Nat.cast_nonneg (α := ℚ) a)]

private theorem sub_sift (f g : ℕ → ℚ) (ps : List ℕ) (d : ℕ) :
    sift (fun j => f j-g j) ps d = sift f ps d - sift g ps d := by
  induction ps generalizing d with
  | nil => rfl
  | cons p ps ih => rw [sift,sift,sift,ih,ih]; linarith only

theorem better_cross {r b : ℕ} (hr : r ≤ b) (hb : b ≤ 1599) :
    ((cop (Ioc 0 r) (Ioc r b)).card : ℚ) ≤
      6181/10000*(r:ℚ)*((b:ℚ)-r) + 5966/10000*b + 64 := by
  have h := cop_upper (Ioc 0 r) (Ioc r b) small (by decide)
  have he : (fun j => count (Ioc 0 r) j * count (Ioc r b) j) =
      fun j => mult r b j - mult r r j := by
    funext j
    simp only [mult,band_count hr,initial_count,mul_sub]
  rw [he,sub_sift] at h
  obtain ⟨h₁,h₂⟩ := shift_bound r (hr.trans hb)
  have h₃ : (0:ℚ) ≤ (b:ℚ)-r := sub_nonneg.mpr (by exact_mod_cast hr)
  have h₄ := mul_le_mul_of_nonneg_right (sub_le_sub h₂ (shift_bound b hb).1)
    (Nat.cast_nonneg (α := ℚ) r)
  linarith only [h,(approximation r b).2,(approximation r r).1,
    mul_le_mul_of_nonneg_right rate_bound.2 (mul_nonneg (Nat.cast_nonneg r) h₃),
    mul_le_mul_of_nonneg_right h₁ h₃,h₄,h₃]

theorem improved (a b r : ℕ) (hr : r ≤ b) (hu : a+b ≤ 1599) :
    30/100*((a:ℚ)+b)^2 - 6181/10000*r*((b:ℚ)-r) -
      77/100*((a:ℚ)+b) - 132 ≤ (reserve a b r : ℚ) := by
  have h : (box a a).card + (box b b).card + 2*(box a b).card ≤
      2*reserve a b r + 8 + 2*(cop (Ioc 0 r) (Ioc r b)).card := by
    unfold reserve pairs
    omega
  have h' : ((box a a).card : ℚ) + (box b b).card + 2*(box a b).card ≤
      2*(reserve a b r : ℚ) + 8 + 2*(cop (Ioc 0 r) (Ioc r b)).card := by
    exact_mod_cast h
  have ha : a ≤ 1599 := by omega
  have hb : b ≤ 1599 := by omega
  linarith only [better_box a a ha ha,better_box b b hb hb,better_box a b ha hb,
    better_cross hr hb,h',Nat.cast_nonneg (α := ℚ) a,Nat.cast_nonneg (α := ℚ) b]

#print axioms improved
end Erdos272.Nonstarred.Cutoff820.AllOrders.Primitive.Drift
