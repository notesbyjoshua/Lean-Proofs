import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Int.Basic

namespace Erdos272.Nonstarred

open Finset

def ThinCell (p : ℕ × ℕ) : Prop :=
  3 ≤ p.1+p.2 ∧ min p.1 p.2 ≤ 1

def thinPrimitivePair (p : ℕ × ℕ) : ℤ × ℤ :=
  if p.1 = 0 then (1,p.2)
  else if p.2 = 0 then (-(p.1 : ℤ),-1)
  else (-(p.1 : ℤ),p.2)

def PrimitiveBadSlot (w : ℤ × ℤ) : Prop :=
  w.1 < w.2 ∧ w.1 ≠ 0 ∧ w.2 ≠ 0 ∧ Nat.Coprime w.1.natAbs w.2.natAbs ∧
    2*w.1 ≠ w.2 ∧ w.1 ≠ -w.2 ∧ w.1 ≠ 2*w.2

theorem thinPrimitivePair_spec {p : ℕ × ℕ} (hp : ThinCell p) :
    let w := thinPrimitivePair p
    PrimitiveBadSlot w ∧ -(p.1 : ℤ) ≤ w.1 ∧ w.2 ≤ (p.2 : ℤ) := by
  obtain ⟨l,r⟩ := p
  have hsize : 3 ≤ l+r := hp.1
  have hthin : min l r ≤ 1 := hp.2
  by_cases hl : l = 0
  · subst l
    simp [thinPrimitivePair, PrimitiveBadSlot, Nat.Coprime]
    omega
  by_cases hr : r = 0
  · subst r
    simp [thinPrimitivePair, hl, PrimitiveBadSlot, Nat.Coprime]
    omega
  rcases le_total l r with hle | hle
  · rw [min_eq_left hle] at hthin
    have h : l = 1 := by omega
    subst l
    simp [thinPrimitivePair, hr, PrimitiveBadSlot, Nat.Coprime]
    omega
  · rw [min_eq_right hle] at hthin
    have h : r = 1 := by omega
    subst r
    simp [thinPrimitivePair, hl, PrimitiveBadSlot, Nat.Coprime]
    omega

theorem thinPrimitivePair_injOn :
    Set.InjOn thinPrimitivePair {p | ThinCell p} := by
  intro p hp q hq he
  have hp' : ThinCell p := hp
  have hq' : ThinCell q := hq
  have hpS : 3 ≤ p.1+p.2 := hp'.1
  have hqS : 3 ≤ q.1+q.2 := hq'.1
  have hl := congrArg Prod.fst he
  have hr := congrArg Prod.snd he
  apply Prod.ext
  · by_cases hp0 : p.1 = 0 <;> by_cases hq0 : q.1 = 0 <;>
      by_cases hpR : p.2 = 0 <;> by_cases hqR : q.2 = 0 <;>
      simp [thinPrimitivePair, hp0, hq0, hpR, hqR] at hl <;> omega
  · by_cases hp0 : p.1 = 0 <;> by_cases hq0 : q.1 = 0 <;>
      by_cases hpR : p.2 = 0 <;> by_cases hqR : q.2 = 0 <;>
      simp [thinPrimitivePair, hp0, hq0, hpR, hqR] at hl hr <;> omega

theorem thin_line_demand_le_supply {D : Finset (ℕ × ℕ)} {P : Finset (ℤ × ℤ)}
    (hD : ∀ p ∈ D, ThinCell p)
    (hP : ∀ p ∈ D, ∀ w : ℤ × ℤ, PrimitiveBadSlot w →
      -(p.1 : ℤ) ≤ w.1 → w.2 ≤ (p.2 : ℤ) → w ∈ P) :
    D.card ≤ P.card := by
  refine card_le_card_of_injOn thinPrimitivePair ?_ ?_
  · intro p hp
    obtain ⟨hbad,hlo,hhi⟩ := thinPrimitivePair_spec (hD p hp)
    exact hP p hp _ hbad hlo hhi
  · exact thinPrimitivePair_injOn.mono (fun _ h => hD _ h)

#print axioms thin_line_demand_le_supply

end Erdos272.Nonstarred
