import Nonstarred.Cutoff820.AllOrders.NormalizedColumns

/-! Integer comparisons on the ordinary counts in a closed price interval.
A different column may win at every order. All divisions are floors. -/
namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber
open Finset

variable {a b p e n P C H K u Y J j : ℕ} {L : ℕ → ℕ} {s : Stage}

def left (p n : ℕ) := up (p*n^2) scale
def right (e n S : ℕ) := min S (e*n^2/scale)

theorem fiber_iff {S : ℕ} :
    (left p n ≤ P ∧ P ≤ right e n S) ↔
      p*n^2 ≤ scale*P ∧ P ≤ S ∧ scale*P ≤ e*n^2 := by
  unfold left right
  rw [up_spec (by decide : 0 < scale),le_min_iff,
    Nat.le_div_iff_mul_le (by decide : 0 < scale),mul_comm P]

/-- Scan only the requested levels in [a,a+k). A missing entry inherits
the next bound, and an empty suffix falls back to the original Y. -/
def backCap (pick : ℕ → Bool) (cap : ℕ → ℕ) (Y : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => Y
  | a, k+1 =>
    let v := backCap pick cap Y (a+1) k
    if pick a then min v (cap a) else v

theorem back_bound {pick : ℕ → Bool} {cap : ℕ → ℕ} (hL : Monotone L)
    (hY : ∀ i, L i ≤ Y) (k : ℕ)
    (hc : ∀ i, a ≤ i → i < a+k → pick i → L i ≤ cap i) :
    L a ≤ backCap pick cap Y a k := by
  induction k generalizing a with
  | zero => exact hY a
  | succ k ih =>
    have he := ih (a := a+1) (fun i hi hj => hc i (by omega) (by omega))
    have hl := (hL (Nat.le_succ a)).trans he
    simp only [backCap]
    split
    · next h => exact le_min hl (hc a le_rfl (by omega) h)
    exact hl

def endpoint (a b H u f Z : ℕ) : Bool :=
  decide (Z+f*a < f*(H+1)+u*a ∧ Z+f*b < f*(H+1)+u*b)

theorem endpoint_sound {f Z : ℕ} (hl : a ≤ P) (hr : P ≤ b)
    (hz : f*C+u*P ≤ Z) (he : endpoint a b H u f Z) : P+C ≤ H := by
  simp only [endpoint,decide_eq_true_eq] at he
  by_contra! hc
  have hm := Nat.mul_le_mul_left f (show H+1 ≤ P+C by omega)
  rcases le_total f u with h|h
  · have ht := Nat.mul_le_mul h (le_refl (P-a))
    have ha := Nat.sub_add_cancel hl
    nlinarith only [hm,ht,he.1,hz,congrArg (fun t => f*t) ha,congrArg (fun t => u*t) ha]
  have ht := Nat.mul_le_mul h (le_refl (b-P))
  have ha := Nat.sub_add_cancel hr
  nlinarith only [hm,ht,he.2,hz,congrArg (fun t => f*t) ha,congrArg (fun t => u*t) ha]

structure Band where
  lo : ℕ
  hi : ℕ
  goal : ℕ
  slope : ℕ
  supply : ℕ

structure Valid (r : Band) (s : Stage) (P C J : ℕ) (L : ℕ → ℕ) : Prop where
  pos : ∀ j, 1 ≤ j → j ≤ J → 0 < s.fee j
  low : ∀ j, 1 ≤ j → j < J → L j ≤ C ∧ L j ≤ s.low j
  weight : ∀ j, 1 ≤ j → j ≤ J →
    j*C ≤ s.W j+(j-1)*s.X + ∑ k ∈ Ico 1 j, L k
  price : ∀ j, 1 ≤ j → j ≤ J →
    s.fee j*C+r.slope*P ≤ r.supply+s.fee j*s.X + ∑ k ∈ Ico 1 j, s.delta k*L k

structure Result extends State where
  good : Bool

def Band.update (r : Band) (s : Stage) (j : ℕ) (v : Result) : Result :=
  let d := if j = 0 then 0 else min v.Y (s.low j)
  let total := v.A + d
  let extra := v.E + s.delta j*d
  let f := s.fee (j+1)
  let Z := r.supply+extra+f*s.X
  let y := min v.Y (min ((s.W (j+1)+total+j*s.X)/(j+1)) ((Z-r.slope*r.lo)/f))
  ⟨⟨y,total,extra⟩, v.good || decide (y+r.hi ≤ r.goal) ||
    endpoint r.lo r.hi r.goal r.slope f Z⟩

def Band.run (r : Band) (s : Stage) (Y : ℕ) : ℕ → Result
  | 0 => ⟨⟨Y,0,0⟩,decide (Y+r.hi ≤ r.goal)⟩
  | j+1 => r.update s j (r.run s Y j)

structure Holds (r : Band) (s : Stage) (P C j : ℕ) (L : ℕ → ℕ) (v : Result) : Prop where
  count : C ≤ v.Y
  total : (∑ k ∈ Ico 1 j, L k) ≤ v.A
  extra : (∑ k ∈ Ico 1 j, s.delta k * L k) ≤ v.E
  good : v.good → P+C ≤ r.goal

variable {r : Band}
theorem run_sound (h : Valid r s P C J L) (hp : r.lo ≤ P) (hb : P ≤ r.hi)
    (hy : C ≤ Y) (hj : j ≤ J) : Holds r s P C j L (r.run s Y j) := by
  induction j with
  | zero =>
    refine ⟨hy,by simp [Band.run],by simp [Band.run],?_⟩
    simp only [Band.run,decide_eq_true_eq]
    omega
  | succ j ih =>
    let v := r.run s Y j
    let d := if j = 0 then 0 else min v.Y (s.low j)
    have hv : Holds r s P C j L v := ih (by omega)
    have hadd (g : ℕ → ℕ) (a : ℕ)
        (ha : (∑ k ∈ Ico 1 j, g k * L k) ≤ a) :
        (∑ k ∈ Ico 1 (j+1), g k * L k) ≤ a+g j*d := by
      by_cases hz : j = 0
      · simp [hz]
      have hl := h.low j (by omega) hj
      have hd : L j ≤ d := by
        simp only [d,if_neg hz]
        exact le_min (hl.1.trans hv.count) hl.2
      rw [sum_Ico_succ_top (by omega : 1 ≤ j)]
      exact Nat.add_le_add ha (Nat.mul_le_mul_left _ hd)
    have ha : (∑ k ∈ Ico 1 (j+1), L k) ≤ v.A+d := by
      simpa using hadd (fun _ => 1) v.A (by simpa using hv.total)
    have he := hadd s.delta v.E hv.extra
    have hw := h.weight (j+1) (by omega) hj
    rw [Nat.add_sub_cancel] at hw
    have hf := h.pos (j+1) (by omega) hj
    have ht := h.price (j+1) (by omega) hj
    let Z := r.supply+(v.E+s.delta j*d)+s.fee (j+1)*s.X
    have hz : s.fee (j+1)*C+r.slope*P ≤ Z := by unfold Z; omega
    let y := min v.Y (min ((s.W (j+1)+(v.A+d)+j*s.X)/(j+1))
      ((Z-r.slope*r.lo)/s.fee (j+1)))
    have hc : C ≤ y := by
      refine le_min hv.count (le_min ((Nat.le_div_iff_mul_le (Nat.succ_pos j)).mpr ?_)
        ((Nat.le_div_iff_mul_le hf).mpr ?_))
      · rw [mul_comm C]
        change (j+1)*C ≤ _
        omega
      rw [mul_comm C]
      have := Nat.mul_le_mul_left r.slope hp
      omega
    refine ⟨hc,ha,he,?_⟩
    change (v.good || decide (y+r.hi ≤ r.goal) ||
      endpoint r.lo r.hi r.goal r.slope (s.fee (j+1)) Z) = true → _
    simp only [Bool.or_eq_true,decide_eq_true_eq]
    rintro ((hg|hg)|hg)
    · exact hv.good hg
    · omega
    exact endpoint_sound hp hb hz hg

theorem two_stage {t : Stage} {L' : ℕ → ℕ}
    (h : Valid r s P C J L) (ht : Valid r t P C j L')
    (hp : r.lo ≤ P) (hb : P ≤ r.hi) (hy : C ≤ Y)
    (hg : ((r.run s Y J).good || (r.run t (r.run s Y J).Y j).good) = true) :
    P+C ≤ r.goal := by
  have hv := run_sound h hp hb hy (le_refl J)
  simp only [Bool.or_eq_true] at hg
  rcases hg with he|he
  · exact hv.good he
  exact (run_sound ht hp hb hv.count (le_refl j)).good he

end Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber
