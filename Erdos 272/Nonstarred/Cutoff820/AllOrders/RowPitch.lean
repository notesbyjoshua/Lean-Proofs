import Nonstarred.Cutoff820.AllOrders.RowCharge
import Nonstarred.Cutoff820.AllOrders.FiberCertificates

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber.Pitch
open Finset

variable {v N m x k d t u p Δ ρ w q E X : ℕ}

def width : ℕ → ℕ → ℕ → ℕ
  | _, _, 0 => 0
  | d, u, j+1 =>
    let old := width d u j
    if d % (j+2) = 0 then max old (u/(j+1)) else old

theorem width_le (j : ℕ) (hj : j ≤ u) :
    2 + width d u j ≤ cliqueWidth d u := by
  induction j with
  | zero => exact Nat.le_add_right _ _
  | succ j ih =>
    have h := ih (by omega)
    rw [width]
    split
    next hd =>
      have hm : j+2 ∈ (Icc 2 (u+1)).filter (fun q => q ∣ d) :=
        mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,Nat.dvd_of_mod_eq_zero hd⟩
      have he := Nat.add_le_add_left (le_sup (f := fun r => u/(r-1)) hm) 2
      change 2 + u/(j+1) ≤ cliqueWidth d u at he
      omega
    exact h

theorem width_ge {i j : ℕ} (hi : 2 ≤ i) (hj : i ≤ j+1) (hd : i ∣ d) :
    u/(i-1) ≤ width d u j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [width]
    by_cases e : i = j+2
    · subst i
      rw [if_pos (Nat.mod_eq_zero_of_dvd hd)]
      exact le_max_right _ _
    have := ih (by omega)
    split <;> omega

theorem width_eq (d u : ℕ) : 2 + width d u u = cliqueWidth d u := by
  apply le_antisymm (width_le u le_rfl)
  apply Nat.add_le_add_left
  apply Finset.sup_le
  intro i hi
  obtain ⟨ha,hd⟩ := mem_filter.mp hi
  exact width_ge (mem_Icc.mp ha).1 (mem_Icc.mp ha).2 hd

def spanTest (N x m k d t p Δ E : ℕ) : Bool :=
  let L := exteriorLength N m k d t
  let L' := exteriorLength x m k d t
  decide (N ≤ E) || decide (stockValue N m + stockValue (N-E-1) L < p + stockValue N L) ||
    decide (stockValue (x-E-1) L' + Δ < stockValue x L')

theorem span_sound (h : spanTest N x m k d t p Δ E) :
    SpanOK N x m k d t p Δ E := by
  simp only [spanTest,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with (ha|ha)|ha
  · exact Or.inl ⟨0,Or.inl rfl,by omega⟩
  · exact Or.inl ⟨N-E,Or.inr ha,by omega⟩
  exact Or.inr ⟨x-E,ha,by omega⟩

def cutTest (v N ρ w q X : ℕ) : Bool :=
  let a := w*(v+1-w)
  let b := v-2*w-X
  decide (2*w < v+1) && decide (a < q) && decide (b*b ≤ 4*(q-a)-1) &&
    (decide ((v+1-ρ)^2 < 4*q) || decide (w*(N-ρ-w)+tri (N-w-X) < q))

theorem cut_sound (h : cutTest v N ρ w q X) :
    2*w < v+1 ∧ w*(v+1-w) < q ∧ cutCap v q w ≤ X ∧ FarOK v N ρ w q X := by
  simp only [cutTest,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := h
  refine ⟨h₁,h₂,?_,fun hq => ⟨N-w-X,h₄.resolve_left (not_lt.mpr hq),by omega⟩⟩
  rw [cutCap,if_pos ⟨h₁,h₂⟩]
  have := Nat.le_sqrt.mpr h₃
  omega

def priceTest (N x m k d t p Δ E X : ℕ) : Bool :=
  let h := max m (t*d)
  let ρ := (k-t)*d+1
  let w := (t-1)*d
  decide (E ≤ X) || (decide (2*t ≤ k+1) &&
    (cutTest N N ρ w (p+stockValue N h-stockValue N m) X ||
      (decide (2*h ≤ x+1) && decide (ρ ≤ x) && cutTest x N ρ w (stockValue x h-Δ) X)))

theorem price_sound (h : priceTest N x m k d t p Δ E X) :
    PriceOK N x m k d t p Δ E X := by
  simp only [priceTest,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with h|⟨ht,h|⟨⟨hs,hr⟩,h⟩⟩
  · exact Or.inl h
  · obtain ⟨_,hp,hc,hf⟩ := cut_sound h
    exact Or.inr ⟨ht,Or.inl ⟨_,by omega,by omega,hc,hf⟩⟩
  obtain ⟨ha,hp,hc,hf⟩ := cut_sound h
  exact Or.inr ⟨ht,Or.inr ⟨_,hs,hr,by omega,by omega,⟨ha,hp,hc⟩,hf⟩⟩

#print axioms width_eq
#print axioms span_sound
#print axioms cut_sound
#print axioms price_sound

/-- Four unsigned fields per pitch. A malformed packet is harmless
because each decoded value is checked in its mathematical role. -/
def exterior (w : ℕ) := w % 65536
def price (w : ℕ) := (w >>> 16) % 65536
def outside (w : ℕ) := (w >>> 32) % 4294967296
def amount (w : ℕ) := (w >>> 64) % 4294967296

def test (N l m u p Δ d w : ℕ) : Bool :=
  let k := m-u
  let x := pitchFirst l k d
  let t := 2 + width d u u
  let E := exterior w
  let X := price w
  spanTest N x m k d t p Δ E && priceTest N x m k d t p Δ E X &&
    splitTest N k d t u X (sharpLine N E d) (min d (N-(k-1)*d)) (outside w) (amount w)

variable {l : ℕ}

theorem test_sound (h : test N l m u p Δ d w) :
    let k := m-u
    let x := pitchFirst l k d
    let t := cliqueWidth d u
    SpanOK N x m k d t p Δ (exterior w) ∧
      PriceOK N x m k d t p Δ (exterior w) (price w) ∧
      charge N k d u (exterior w) (price w) ≤ amount w := by
  simp only [test,Bool.and_eq_true,width_eq] at h
  exact ⟨span_sound h.1.1,price_sound h.1.2,split_sound h.2⟩

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => total f j + amount (f (j+1))

theorem total_eq (f : ℕ → ℕ) (z : ℕ) :
    total f z = ∑ j ∈ Icc 1 z, amount (f j) := by
  induction z with
  | zero => simp [total]
  | succ z ih =>
    have he : Icc 1 (z+1) = insert (z+1) (Icc 1 z) := by
      ext j
      simp only [mem_insert,mem_Icc]
      omega
    rw [total,ih,he,sum_insert (by simp),add_comm]

def check (N l m u p Δ Y : ℕ) (f : ℕ → ℕ) :=
  let z := (N-1)/(m-u-1)
  every (fun j => test N l m u p Δ j (f j)) 1 z && Nat.ble (total f z) Y

theorem check_sound {Y : ℕ} {f : ℕ → ℕ} (h : check N l m u p Δ Y f) :
    PitchTests N l m u p Δ (fun j => exterior (f j)) (fun j => price (f j)) ∧
      pitchSum N m u (fun j => exterior (f j)) (fun j => price (f j)) ≤ Y := by
  simp only [check,Bool.and_eq_true] at h
  have ht (j : ℕ) (hj : j ∈ Icc 1 ((N-1)/(m-u-1))) :=
    test_sound (every_sound (k := (N-1)/(m-u-1)) (l := 1) (n := j)
      (f := fun z => test N l m u p Δ z (f z)) h.1 (mem_Icc.mp hj).1
      (by have := (mem_Icc.mp hj).2; omega))
  refine ⟨fun j hj => ⟨(ht j hj).1,(ht j hj).2.1⟩,?_⟩
  have hy := Nat.le_of_ble_eq_true h.2
  rw [total_eq] at hy
  exact (sum_le_sum fun j hj => (ht j hj).2.2).trans hy

def shortage (l N m p Δ : ℕ) (pair : Bool) :=
  every (fun v => Nat.ble (stockValue v m - forced p v (lossAt pair m v)) Δ) l (N+1-l)

theorem low_sound {q : Box} {i : Interval} {t : Table} {a : ℕ} {pair : Bool} {f : ℕ → ℕ}
    (hm : m = lowerSize q a) (hu : 2*u+2 ≤ m) (ha : pair → a = 0)
    (hd : shortage q.l q.N m i.p Δ pair)
    (ht : check q.N q.l m u (forced i.p q.l (lossAt pair m q.N)) Δ (t.low a u) f) :
    NumericLow q i t a u := by
  subst m
  refine ⟨hu,pair,Δ,_,_,ha,?_,check_sound ht⟩
  intro v hl hN
  unfold shortage at hd
  have hh := every_sound hd hl (by omega)
  exact Nat.le_of_ble_eq_true hh

#print axioms test_sound
#print axioms total_eq
#print axioms check_sound
#print axioms low_sound
end Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber.Pitch
