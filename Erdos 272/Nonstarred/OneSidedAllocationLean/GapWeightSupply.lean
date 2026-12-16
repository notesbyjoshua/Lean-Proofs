import Nonstarred.OneSidedAllocationLean.DeepGapMarks
import Mathlib.Algebra.Order.Floor.Semiring

namespace Erdos272.Nonstarred

open Finset

theorem triangular_gap_weight_supply {D : ℝ} (hD : 0 < D) (n : ℕ) :
    (∑ d ∈ Icc 1 n, max 0 (1-(d : ℝ)/D)) ≤ D/2 := by
  let m := min n ⌊D⌋₊
  let W := fun d : ℕ => max (0 : ℝ) (1-(d : ℝ)/D)
  have hmn : m ≤ n := min_le_left _ _
  have hs : Icc 1 m ⊆ Icc 1 n := by
    intro d hd
    exact mem_Icc.mpr ⟨(mem_Icc.mp hd).1,(mem_Icc.mp hd).2.trans hmn⟩
  have he : (∑ d ∈ Icc 1 n, W d) = ∑ d ∈ Icc 1 m, W d := by
    symm
    apply sum_subset hs
    intro d hd hd'
    have h : ⌊D⌋₊ < d := by
      have hle := (mem_Icc.mp hd).2
      have hlt : m < d := by
        by_contra! hm
        exact hd' (mem_Icc.mpr ⟨(mem_Icc.mp hd).1,hm⟩)
      dsimp [m] at hlt
      omega
    have h' : D ≤ (d : ℝ) := (Nat.lt_floor_add_one D).le.trans (by exact_mod_cast h)
    exact max_eq_left (sub_nonpos.mpr ((le_div_iff₀ hD).mpr (by simpa using h')))
  have hw (d : ℕ) (hd : d ∈ Icc 1 m) : W d = 1-(d : ℝ)/D := by
    have hd' : d ≤ ⌊D⌋₊ := (mem_Icc.mp hd).2.trans (min_le_right _ _)
    have hle : (d : ℝ) ≤ D := (show (d : ℝ) ≤ (⌊D⌋₊ : ℕ) by exact_mod_cast hd').trans
      (Nat.floor_le hD.le)
    exact max_eq_right (sub_nonneg.mpr ((div_le_iff₀ hD).mpr (by simpa using hle)))
  have hi : Icc 1 m = Ico 1 (m+1) := by
    ext d
    simp only [mem_Icc,mem_Ico]
    omega
  have hmSum : (∑ d ∈ Icc 1 m, (d : ℝ)) = (m : ℝ)*(m+1)/2 := by
    rw [hi,sum_Ico_eq_sub _ (show 1 ≤ m+1 by omega)]
    simp only [range_one,sum_singleton,Nat.cast_zero,sub_zero]
    have h := congrArg (fun j : ℕ => (j : ℝ)) (sum_range_id_mul_two (m+1))
    simp only [Nat.add_sub_cancel] at h
    push_cast at h
    linarith only [h]
  change (∑ d ∈ Icc 1 n, W d) ≤ _
  rw [he,sum_congr rfl hw,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← sum_div,
    Nat.card_Icc,Nat.add_sub_cancel,hmSum]
  apply (le_div_iff₀ (show (0 : ℝ) < 2 by norm_num)).2
  have hmul : 0 ≤ (D-(m : ℝ))^2+(m : ℝ) := add_nonneg (sq_nonneg _) (Nat.cast_nonneg m)
  have he' : ((m : ℝ)-(m : ℝ)*(m+1)/2/D)*2*D = 2*m*D-m*(m+1) := by
    field_simp
    ring
  apply le_of_mul_le_mul_right _ hD
  rw [he']
  nlinarith only [hmul]

theorem deep_large_member_bound {n t h : ℕ} {F S : Finset (Finset ℕ)}
    (hn : 1 < n) (ht : 0 < t) (hh : 0 < h)
    (hF : Admissible n F) (hS : S ⊆ F)
    (hsize : ∀ A ∈ S, t < A.card)
    (hdeep : ∀ A ∈ S, ∀ P, LongestAPCore A P → h ≤ (A \ P).card) :
    (S.card : ℝ) ≤ 2*(n : ℝ)^3/((t : ℝ)^2*h) := by
  let D : ℝ := 2*((n : ℝ)-1)/t
  have hn₀ : 1 < (n : ℝ) := by exact_mod_cast hn
  have ht₀ : 0 < (t : ℝ) := by exact_mod_cast ht
  have hh₀ : 0 < (h : ℝ) := by exact_mod_cast hh
  have hD : 0 < D := div_pos (by linarith) ht₀
  have he : ((n : ℝ)-1)/D = (t : ℝ)/2 := by
    have hne : 2*((n : ℝ)-1) ≠ 0 := by linarith
    dsimp [D]
    field_simp [hne, ht₀.ne'] <;> ring
  have hmarks := deep_owner_mark_catalogue hF hS ht hsize hdeep hD he.le (triangular_gap_weight_supply hD n)
  have hpos : 0 < (t : ℝ)^2*h := by positivity
  apply (le_div_iff₀ hpos).2
  have hb := mul_le_mul_of_nonneg_right hmarks (show 0 ≤ 2*(t : ℝ) by positivity)
  have he' : (n : ℝ)^2*(D/2)*(2*t) = 2*(n : ℝ)^2*((n : ℝ)-1) := by
    dsimp [D]
    field_simp
    <;> ring
  rw [he'] at hb
  have hc := sq_nonneg (n : ℝ)
  nlinarith only [hb,hc]

#print axioms triangular_gap_weight_supply
#print axioms deep_large_member_bound

end Erdos272.Nonstarred
