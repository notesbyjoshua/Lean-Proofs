import Optional.SignedIncidence

open scoped BigOperators

namespace Erdos272.N15

section
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

def directionValue (P : I → J → ℝ) (u : J → ℝ) (a : I) : ℝ :=
  ∑ j, P a j * u j

theorem combination_energy (P : I → J → ℝ) (v : I → ℝ) :
    (∑ j, (rowCombination P v j)^2) =
      ∑ a, ∑ b, v a * v b * (∑ j, P a j * P b j) := by
  classical
  simp only [rowCombination, LinearMap.coe_mk, AddHom.coe_mk, pow_two, Finset.mul_sum]
  calc
    _ = ∑ j, ∑ b, ∑ a, (v a * P a j) * (v b * P b j) := by simp only [Finset.sum_mul]
    _ = ∑ b, ∑ j, ∑ a, (v a * P a j) * (v b * P b j) := Finset.sum_comm
    _ = ∑ b, ∑ a, ∑ j, (v a * P a j) * (v b * P b j) := by
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ j, (v a * P a j) * (v b * P b j) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem signed_gram_energy (P : I → J → ℝ) (Q : I → K → ℝ) (d : I → ℝ) [DecidableEq I]
    (hGram : ∀ a b, (∑ j, P a j * P b j) - (∑ k, Q a k * Q b k) =
      if a = b then d a else 0) (z : I → ℝ) :
    ∑ a, d a * (z a)^2 ≤ ∑ j, (rowCombination P z j)^2 := by
  have h :
      (∑ j, (rowCombination P z j)^2) - (∑ k, (rowCombination Q z k)^2) =
        ∑ a, d a * (z a)^2 := by
    rw [combination_energy, combination_energy, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_sub_distrib]
    simp only [← mul_sub, hGram, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  have hQ : 0 ≤ ∑ k, (rowCombination Q z k)^2 :=
    Finset.sum_nonneg fun k _ => sq_nonneg _
  linarith

omit [Fintype K] in
/-- The square full-rank case needs only a preimage of the direction and completion of squares. -/
theorem direction_energy_of_preimage (P : I → J → ℝ) (d : I → ℝ) (u : J → ℝ)
    (hpreimage : ∃ z, rowCombination P z = u) (hd : ∀ a, 0 ≤ d a)
    (henergy : ∀ z : I → ℝ, ∑ a, d a * (z a)^2 ≤ ∑ j, (rowCombination P z j)^2)
    (hzero : ∀ a, d a = 0 → directionValue P u a = 0) :
    ∑ j, (u j)^2 ≤ ∑ a, (directionValue P u a)^2 / d a := by
  obtain ⟨z, hz⟩ := hpreimage
  have he : ∑ a, z a * directionValue P u a = ∑ j, (u j)^2 := by
    simp only [directionValue, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp only [← mul_assoc, ← Finset.sum_mul]
    change rowCombination P z j * u j = (u j)^2
    rw [hz, pow_two]
  have hE := henergy z
  rw [hz] at hE
  have hpoint (a : I) :
      2 * (z a * directionValue P u a) - d a * (z a)^2 ≤
        (directionValue P u a)^2 / d a := by
    by_cases hn : d a = 0
    · simp [hn, hzero a hn]
    have hp : 0 < d a := lt_of_le_of_ne (hd a) (Ne.symm hn)
    apply (le_div_iff₀ hp).mpr
    nlinarith [sq_nonneg (d a * z a - directionValue P u a)]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hpoint a)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, he] at hsum
  linarith

omit [Fintype K] in
theorem rank_tight_direction (P : I → J → ℝ) (d : I → ℝ) (u : J → ℝ)
    (hsurj : Function.Surjective (rowCombination P)) (hd : ∀ a, 0 ≤ d a)
    (henergy : ∀ z : I → ℝ, ∑ a, d a * (z a)^2 ≤ ∑ j, (rowCombination P z j)^2)
    (hzero : ∀ a, d a = 0 → directionValue P u a = 0) :
    ∑ j, (u j)^2 ≤ ∑ a, (directionValue P u a)^2 / d a :=
  direction_energy_of_preimage P d u (hsurj u) hd henergy hzero

omit [Fintype K] in
/-- Per-row weights give a linear necessary condition even if a zero-diagonal row distinguishes the direction. -/
theorem rank_tight_direction_with_zero_rows (P : I → J → ℝ) (d : I → ℝ) (u : J → ℝ)
    (hcard : Fintype.card I = Fintype.card J) (hinj : Function.Injective (rowCombination P))
    (hd : ∀ a, 0 ≤ d a)
    (henergy : ∀ z : I → ℝ, ∑ a, d a * (z a)^2 ≤ ∑ j, (rowCombination P z j)^2) :
    let norm := ∑ j, (u j)^2
    norm ≤ ∑ a, if d a = 0 then
      if directionValue P u a = 0 then 0 else norm
      else (directionValue P u a)^2 / d a := by
  classical
  let norm := ∑ j, (u j)^2
  let w := fun a : I => if d a = 0 then
      if directionValue P u a = 0 then 0 else norm
      else (directionValue P u a)^2 / d a
  change norm ≤ ∑ a, w a
  by_cases h : ∃ a, d a = 0 ∧ directionValue P u a ≠ 0
  · obtain ⟨a, ha, hna⟩ := h
    have hw : w a = norm := by simp [w, ha, hna]
    rw [← hw]
    apply Finset.single_le_sum (fun b _ => ?_) (Finset.mem_univ a)
    unfold w
    split
    · split
      · exact le_rfl
      · exact Finset.sum_nonneg fun j _ => sq_nonneg (u j)
    · exact div_nonneg (sq_nonneg _) (hd b)
  · have hz (a : I) (ha : d a = 0) : directionValue P u a = 0 := by
      by_contra he
      exact h ⟨a, ha, he⟩
    have hs : Function.Surjective (rowCombination P) := by
      have hf : Module.finrank ℝ (I → ℝ) = Module.finrank ℝ (J → ℝ) := by
        simpa only [Module.finrank_pi, Module.finrank_self, mul_one] using hcard
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hf).mp hinj
    calc
      norm ≤ ∑ a, (directionValue P u a)^2 / d a :=
        rank_tight_direction P d u hs hd henergy hz
      _ = ∑ a, w a := by
        apply Finset.sum_congr rfl
        intro a _
        by_cases ha : d a = 0
        · simp [w, ha, hz a ha]
        · simp [w, ha]

end

end Erdos272.N15

#print axioms Erdos272.N15.signed_gram_energy
#print axioms Erdos272.N15.rank_tight_direction
#print axioms Erdos272.N15.rank_tight_direction_with_zero_rows
