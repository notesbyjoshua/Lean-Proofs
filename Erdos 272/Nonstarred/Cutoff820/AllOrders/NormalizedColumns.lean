import Nonstarred.Cutoff820.AllOrders.NormalizedTree
import Mathlib.Algebra.BigOperators.Intervals

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized
open Finset

def up (a b : ℕ) := (a+(b-1))/b

theorem up_spec {a b t : ℕ} (hb : 0 < b) : up a b ≤ t ↔ a ≤ b*t := by
  unfold up
  rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hb,Nat.succ_mul,mul_comm t]
  omega

theorem up_bound (a : ℕ) {b : ℕ} (hb : 0 < b) : a ≤ b*up a b :=
  (up_spec hb).mp le_rfl

/-- K-u*p may be negative. Rounding its positive part after adding z
gives a sound nonnegative cap, even in that case. -/
theorem price_cap {D x y p f z u : ℕ} (hf : 0 < f) (hp : p*D ≤ x)
    (h : f*y + u*x ≤ z*D) : y ≤ up (z-u*p) f * D := by
  apply Nat.le_of_mul_le_mul_left _ hf
  have hm : z ≤ f*up (z-u*p) f + u*p := Nat.sub_le_iff_le_add.mp (up_bound _ hf)
  nlinarith only [Nat.mul_le_mul_left u hp,h,Nat.mul_le_mul_right D hm]

structure Stage where
  X : ℕ
  W : ℕ → ℕ
  fee : ℕ → ℕ
  low : ℕ → ℕ

structure State where
  Y : ℕ
  A : ℕ
  E : ℕ

def Stage.delta (s : Stage) (j : ℕ) := s.fee (j+1)-s.fee j

def Stage.step (s : Stage) (i : Record) (j : ℕ) (v : State) : State :=
  let d := if j = 0 then 0 else min v.Y (s.low j)
  let a := v.A+d
  let e := v.E+s.delta j*d
  let f := s.fee (j+1)
  ⟨min v.Y (min (up (s.W (j+1)+j*s.X+a) (j+1))
    (up (i.K+e+f*s.X-i.u*i.p) f)), a, e⟩

def Stage.run (s : Stage) (i : Record) (Y : ℕ) : ℕ → State
  | 0 => ⟨Y,0,0⟩
  | j+1 => s.step i j (s.run i Y j)

/-- L contains actual low-count numerators. The two sums retain the bounds
valid on entry to each column, with different weights. -/
structure Inputs (s : Stage) (i : Record) (D x y J : ℕ) (L : ℕ → ℕ) : Prop where
  pos : ∀ j, 1 ≤ j → j ≤ J → 0 < s.fee j
  low : ∀ j, 1 ≤ j → j < J → L j ≤ y ∧ L j ≤ s.low j * D
  weight : ∀ j, 1 ≤ j → j ≤ J →
    j*y ≤ (s.W j+(j-1)*s.X)*D + ∑ k ∈ Ico 1 j, L k
  price : ∀ j, 1 ≤ j → j ≤ J →
    s.fee j*y+i.u*x ≤ (i.K+s.fee j*s.X)*D + ∑ k ∈ Ico 1 j, s.delta k*L k

structure Invariant (s : Stage) (D y j : ℕ) (L : ℕ → ℕ) (v : State) : Prop where
  count : y ≤ v.Y*D
  total : (∑ k ∈ Ico 1 j, L k) ≤ v.A*D
  extra : (∑ k ∈ Ico 1 j, s.delta k*L k) ≤ v.E*D

variable {s : Stage} {i : Record} {D x y Y J j : ℕ} {L : ℕ → ℕ}

theorem Stage.induction_bound (h : Inputs s i D x y J L) (hp : i.p*D ≤ x)
    (hy : y ≤ Y*D) (hj : j ≤ J) : Invariant s D y j L (s.run i Y j) := by
  induction j with
  | zero => exact ⟨hy,by simp [run],by simp [run]⟩
  | succ j ih =>
    let v := s.run i Y j
    let d := if j = 0 then 0 else min v.Y (s.low j)
    have hv : Invariant s D y j L v := ih (by omega)
    have hadd (g : ℕ → ℕ) (a : ℕ)
        (ha : (∑ k ∈ Ico 1 j, g k * L k) ≤ a*D) :
        (∑ k ∈ Ico 1 (j+1), g k * L k) ≤ (a+g j*d)*D := by
      by_cases hz : j = 0
      · simp [hz]
      have hl := h.low j (by omega) hj
      have hd : L j ≤ d*D := by
        simp only [d,if_neg hz]
        rcases le_total v.Y (s.low j) with e|e
        · rw [min_eq_left e]
          exact hl.1.trans hv.count
        rw [min_eq_right e]
        exact hl.2
      rw [sum_Ico_succ_top (by omega : 1 ≤ j),add_mul,mul_assoc]
      exact Nat.add_le_add ha (Nat.mul_le_mul_left _ hd)
    have ha : (∑ k ∈ Ico 1 (j+1), L k) ≤ (v.A+d)*D := by
      simpa using hadd (fun _ => 1) v.A (by simpa using hv.total)
    have he := hadd s.delta v.E hv.extra
    have hw := h.weight (j+1) (by omega) hj
    rw [Nat.add_sub_cancel] at hw
    have hf := h.pos (j+1) (by omega) hj
    have ht := h.price (j+1) (by omega) hj
    refine ⟨?_,ha,he⟩
    change y ≤ min v.Y (min (up (s.W (j+1)+j*s.X+(v.A+d)) (j+1))
      (up (i.K+(v.E+s.delta j*d)+s.fee (j+1)*s.X-i.u*i.p) (s.fee (j+1)))) * D
    have dist (a b : ℕ) : min a b * D = min (a*D) (b*D) := by
      rcases le_total a b with h|h
      · rw [min_eq_left h,min_eq_left (Nat.mul_le_mul_right D h)]
      rw [min_eq_right h,min_eq_right (Nat.mul_le_mul_right D h)]
    rw [dist,dist]
    refine le_min hv.count (le_min ?_ (price_cap hf hp ?_))
    · apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos j)
      have hb := up_bound (s.W (j+1)+j*s.X+(v.A+d)) (Nat.succ_pos j)
      nlinarith only [hw,ha,Nat.mul_le_mul_right D hb]
    · nlinarith only [ht,he]

theorem Stage.result (h : Inputs s i D x y J L) (hp : i.p*D ≤ x)
    (hy : y ≤ Y*D) (hj : 1 ≤ J) :
    y ≤ (s.run i Y J).Y*D ∧
    s.fee J*y+i.u*x ≤ (i.K+((s.run i Y J).E+s.fee J*s.X))*D := by
  have hv := induction_bound h hp hy (le_refl J)
  exact ⟨hv.count,by nlinarith only [h.price J hj le_rfl,hv.extra]⟩

def Stage.matchesRecord (s : Stage) (i : Record) (Y : ℕ) : Bool :=
  let v := s.run i Y i.j
  if i.f = 0 then decide (i.z = v.Y)
  else decide (i.f = s.fee i.j ∧ i.z = v.E+s.fee i.j*s.X)

theorem Stage.support (hj : 1 ≤ i.j) (hm : s.matchesRecord i Y)
    (ha : i.p*D ≤ x → y ≤ Y*D ∧ Inputs s i D x y i.j L) :
    i.support D x y := by
  intro hp
  have hv := result (ha hp).2 hp (ha hp).1 hj
  simp only [matchesRecord] at hm
  split at hm
  · next hf =>
    rw [if_pos hf,of_decide_eq_true hm]
    exact hv.1
  · next hf =>
    obtain ⟨he,hz⟩ := of_decide_eq_true hm
    rw [if_neg hf,he,hz]
    exact hv.2

/-- In the second stage only Y is carried over. The new exception set
requires both sums to restart at zero. -/
theorem Stage.two_stage {t : Stage} {L' : ℕ → ℕ}
    (hj : 1 ≤ i.j) (hJ : 1 ≤ J) (hy : y ≤ Y*D)
    (hm : t.matchesRecord i (s.run i Y J).Y)
    (ha : i.p*D ≤ x → Inputs s i D x y J L ∧ Inputs t i D x y i.j L') :
    i.support D x y := by
  apply support (L := L') hj hm
  intro hp
  exact ⟨(result (ha hp).1 hp hy hJ).1,(ha hp).2⟩

end Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized
