import Nonstarred.RefinedTailLean.PrimeTail

namespace Erdos272.Nonstarred

open Finset
open scoped BigOperators

def windowOffsets (l r : ℕ) : Finset ℤ := (Icc (-(l : ℤ)) (r : ℤ)).erase 0

def windowMultiples (l r j : ℕ) : Finset ℤ :=
  (windowOffsets l r).filter fun x => j ∣ x.natAbs

theorem window_multiples_card {l r j : ℕ} (hj : 0 < j) :
    (windowMultiples l r j).card = l/j+r/j := by
  let L := (Icc 1 (l/j)).image fun i : ℕ => -((i*j : ℕ) : ℤ)
  let R := (Icc 1 (r/j)).image fun i : ℕ => ((i*j : ℕ) : ℤ)
  have hslot {a : ℕ} (ha : a ≠ 0) (hd : j ∣ a) :
      ∀ m : ℕ, a ≤ m → ∃ i ∈ Icc 1 (m/j), a = i*j := by
    intro m hm
    obtain ⟨i,hi⟩ := hd
    rw [mul_comm] at hi
    have hi₀ : i ≠ 0 := fun he => ha (by simpa [he] using hi)
    exact ⟨i,mem_Icc.mpr ⟨by omega,
      (Nat.le_div_iff_mul_le hj).mpr (hi ▸ hm)⟩,hi⟩
  have hset : windowMultiples l r j = L∪R := by
    ext x
    simp only [windowMultiples,windowOffsets,mem_filter,mem_erase,mem_Icc,mem_union]
    constructor
    · rintro ⟨⟨h₀,hl,hr⟩,hd⟩
      rcases lt_or_gt_of_ne h₀ with hneg | hpos
      · obtain ⟨i,hi,he⟩ := hslot (a := x.natAbs) (by omega) hd l (by omega)
        exact Or.inl (mem_image.mpr ⟨i,hi,by omega⟩)
      · obtain ⟨i,hi,he⟩ := hslot (a := x.natAbs) (by omega) hd r (by omega)
        exact Or.inr (mem_image.mpr ⟨i,hi,by omega⟩)
    · rintro (h | h)
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp hi
        have hm := (Nat.le_div_iff_mul_le hj).mp hi₂
        have hp : 0 < i*j := Nat.mul_pos (by omega) hj
        exact ⟨⟨by omega,by omega,by omega⟩,by simp only [Int.natAbs_neg,Int.natAbs_natCast]; exact dvd_mul_left j i⟩
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp hi
        have hm := (Nat.le_div_iff_mul_le hj).mp hi₂
        have hp : 0 < i*j := Nat.mul_pos (by omega) hj
        exact ⟨⟨by omega,by omega,by omega⟩,by simp only [Int.natAbs_neg,Int.natAbs_natCast]; exact dvd_mul_left j i⟩
  have hinj : Function.Injective fun i : ℕ => i*j :=
    fun i k h => (Nat.mul_left_inj hj.ne').mp h
  have hL : L.card = l/j := by
    dsimp [L]
    rw [card_image_of_injective _ (show Function.Injective (fun i : ℕ => -((i*j : ℕ) : ℤ)) by
      intro i k h; change -((i*j : ℕ) : ℤ) = -((k*j : ℕ) : ℤ) at h; exact hinj (by exact_mod_cast neg_inj.mp h)),Nat.card_Icc]
    simp
  have hR : R.card = r/j := by
    dsimp [R]
    rw [card_image_of_injective _ (show Function.Injective (fun i : ℕ => ((i*j : ℕ) : ℤ)) by
      intro i k h; change ((i*j : ℕ) : ℤ) = ((k*j : ℕ) : ℤ) at h; exact hinj (by exact_mod_cast h)),Nat.card_Icc]
    simp
  have hdis : Disjoint L R := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨i,hi,he⟩ := mem_image.mp hx
    obtain ⟨k,_,he'⟩ := mem_image.mp hy
    have hp := Nat.mul_pos ((mem_Icc.mp hi).1) hj
    omega
  rw [hset,card_union_of_disjoint hdis,hL,hR]

theorem window_offsets_card (l r : ℕ) : (windowOffsets l r).card = l+r := by
  simpa [windowMultiples] using window_multiples_card (l := l) (r := r) (j := 1) (by decide)

theorem window_multiples_rounding {l r j : ℕ} (hj : 0 < j) :
    ((windowMultiples l r j).card : ℝ) ≤ ((l+r : ℕ) : ℝ)/j ∧
      ((l+r : ℕ) : ℝ)/j < ((windowMultiples l r j).card : ℝ)+2 := by
  rw [window_multiples_card hj]
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  constructor
  · apply (le_div_iff₀ hj').2
    exact_mod_cast (show (l/j+r/j)*j ≤ l+r by
      rw [add_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self l j) (Nat.div_mul_le_self r j))
  · apply (div_lt_iff₀ hj').2
    exact_mod_cast (show l+r < (l/j+r/j+2)*j by
      have hl := Nat.mod_add_div l j
      have hr := Nat.mod_add_div r j
      have hml := Nat.mod_lt l hj
      have hmr := Nat.mod_lt r hj
      simp only [add_mul]
      rw [mul_comm (l/j) j, mul_comm (r/j) j, two_mul]
      omega)

#print axioms window_multiples_rounding

end Erdos272.Nonstarred
