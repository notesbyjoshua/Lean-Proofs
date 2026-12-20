import Nonstarred.Cutoff820.AllOrders.Grid
import Nonstarred.Cutoff820.AllOrders.BoxTerms
import Mathlib.Tactic.FieldSimp

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Reference.Grid

noncomputable def q : ℝ := Q
theorem qpos : 0 < q := by unfold q; exact_mod_cast (by decide : 0 < Q)
theorem Ncast : (N:ℝ) = 819*q := by unfold N q; push_cast; rfl

noncomputable def unitVal (x : ℕ) : ℝ := x/q
noncomputable def box (C : Cell) : Box :=
  ⟨unitVal C.a, unitVal C.b, unitVal C.l, unitVal C.r, unitVal C.i, unitVal C.j⟩

theorem coord (x : ℕ) : q*unitVal x = x := mul_div_cancel₀ _ qpos.ne'

theorem sq_cut (a b : ℕ) : squarePos ((a:ℝ) - b) = ↑((a-b)^2 : ℕ) := by
  unfold squarePos
  rcases le_total b a with h|h
  · rw [Nat.cast_pow,Nat.cast_sub h,max_eq_left (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h,max_eq_right (sub_nonpos.mpr (by exact_mod_cast h))]
    norm_num

theorem area_le (m w k : ℕ) :
    squarePos (2*(m:ℝ)-k) - squarePos ((w:ℝ)-k) - squarePos (2*(m:ℝ)-w-k) ≤
      (area m w k : ℝ) := by
  rw [show 2*(m:ℝ) = ↑(2*m : ℕ) by push_cast; rfl,
    sub_sub (↑(2*m : ℕ) : ℝ) w k,← Nat.cast_add,sq_cut,sq_cut,sq_cut]
  unfold area
  rw [← Nat.sub_sub]
  have cross (x y z t : ℝ) (h : x ≤ t+y+z) : x-y-z ≤ t := by linarith
  apply cross
  exact_mod_cast (show (2*m-k)^2 ≤ (2*m-k)^2-(w-k)^2-(2*m-w-k)^2+(w-k)^2+(2*m-w-k)^2 by omega)

theorem area_scale {R u v s : ℝ} (hr : 0 < R) (m w k : ℕ)
    (hm : R*(u+v) = m) (hw : 2*R*u = w) (hk : 2*R*(s-1/2) = k) :
    8*R^2*(stockArea u v s - 1/8) ≤ (area m w k:ℝ) := by
  apply le_trans _ (area_le m w k)
  rw [← hm,← hw,← hk,
    show 2*(R*(u+v))-2*R*(s-1/2) = 2*R*(u+v-s+1/2) by ring,
    show 2*R*u-2*R*(s-1/2) = 2*R*(u-s+1/2) by ring,
    show 2*(R*(u+v))-2*R*u-2*R*(s-1/2) = 2*R*(v-s+1/2) by ring]
  simp only [squarePos_scale (show 0 ≤ 2*R by positivity)]
  unfold stockArea
  exact le_of_eq (by ring)

theorem clamp_scale {R M i j : ℝ} (hr : 0 < R) {m a b : ℕ}
    (hm : R*M = m) (hi : R*i = a) (hj : R*j = b) :
    2*R*projectHalf M i j = (clip m a b:ℝ) := by
  unfold projectHalf clip
  rw [mul_min_of_nonneg _ _ (by positivity),mul_max_of_nonneg _ _ (by positivity),
    Nat.cast_min,Nat.cast_max,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,
    ← hm,← hi,← hj]
  ring_nf

variable {C : Cell} {d : ℕ}

theorem cast_gap {x : ℕ} (hx : x ≤ N) :
    q*(819-unitVal x) = ↑(N-x : ℕ) := by
  rw [mul_sub,coord,Nat.cast_sub hx,Ncast,mul_comm q]

theorem cast_height (ha : Q ≤ C.a) (d : ℕ) :
    2*(q*d)*(unitVal C.a-1/2) = ↑((2*C.a-Q)*d : ℕ) := by
  rw [Nat.cast_mul,Nat.cast_sub (by omega : Q ≤ 2*C.a),Nat.cast_mul,Nat.cast_ofNat,
    ← coord C.a,show (Q:ℝ) = q from rfl]
  ring

theorem area_stock {u v : ℝ} (hd : 0 < d) (ha : Q ≤ C.a) (m w : ℕ)
    (hm : q*d*(u+v) = m) (hw : 2*(q*d)*u = w) :
    8*(q*d)^2*stockArea u v (unitVal C.a) ≤
      ↑(area m w ((2*C.a-Q)*d) + (d*Q)^2 : ℕ) := by
  have hp : 0 < q*d := mul_pos qpos (by positivity)
  have h := area_scale hp m w _ hm hw (cast_height ha d)
  rw [Nat.cast_add,Nat.cast_pow,Nat.cast_mul,show (Q:ℝ) = q from rfl]
  linarith only [h]

theorem A_le (ha : Q ≤ C.a) (hl : C.l ≤ N) (hd : 0 < d) :
    8*(q*d)^2*upperA (box C) d ≤ (A8 C d:ℝ) := by
  let M := (819-unitVal C.l)/d+1
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have cancel (x : ℝ) : q*d*(x/d) = q*x := by field_simp; ring
  have hM : q*d*M = ↑(N-C.l+d*Q : ℕ) := by
    unfold M
    rw [mul_add,cancel,cast_gap hl,Nat.cast_add,Nat.cast_mul,mul_one,mul_comm q]
    rfl
  unfold upperA A8
  dsimp only [box]
  apply area_stock hd ha
  · rw [add_sub_cancel]
    exact hM
  · exact clamp_scale (mul_pos qpos hp) hM ((cancel _).trans (coord _)) ((cancel _).trans (coord _))

theorem S_le (ha : Q ≤ C.a) (hd : 0 < d) (odd : Bool) :
    8*(q*d)^2*upperS (box C) odd d ≤ (S8 C odd d:ℝ) := by
  unfold upperS S8
  split
  · simp
  unfold balanced
  dsimp only [box]
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have h : 2*(q*d)*(819/(2*d)+1) = ↑(N+2*d*Q : ℕ) := by
    rw [Nat.cast_add,Ncast,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,show (Q:ℝ) = q from rfl]
    field_simp
    ring
  apply area_stock hd ha
  · rw [← h]; exact by ring
  · exact h

#print axioms A_le
#print axioms S_le
end Erdos272.Nonstarred.Cutoff820.AllOrders.Reference.Grid
