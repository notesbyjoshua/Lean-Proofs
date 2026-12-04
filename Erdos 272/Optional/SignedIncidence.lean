import Optional.Family
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace Erdos272

theorem signedDiagonal_support {I J : Type*} [Fintype I] [Fintype J]
    (d v : I → ℝ) (q : J → ℝ) (hd : ∀ i, 0 ≤ d i)
    (he : (∑ i, d i * (v i)^2) = -(∑ j, (q j)^2)) :
    (∀ i, 0 < d i → v i = 0) ∧ (∀ j, q j = 0) := by
  classical
  have hD : 0 ≤ ∑ i, d i * (v i)^2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hd i) (sq_nonneg (v i)))
  have hQ : 0 ≤ ∑ j, (q j)^2 :=
    Finset.sum_nonneg (fun j _ => sq_nonneg (q j))
  have hD0 : (∑ i, d i * (v i)^2) = 0 := by linarith
  have hQ0 : (∑ j, (q j)^2) = 0 := by linarith
  constructor
  · intro i hdi
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (hd i) (sq_nonneg (v i)))).mp hD0 i (Finset.mem_univ i)
    have hsq : (v i)^2 = 0 := (mul_eq_zero.mp hz).resolve_left (ne_of_gt hdi)
    simpa [pow_two] using hsq
  · intro j
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => sq_nonneg (q j))).mp hQ0 j (Finset.mem_univ j)
    simpa [pow_two] using hz

section
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

def rowCombination (P : I → J → ℝ) : (I → ℝ) →ₗ[ℝ] (J → ℝ) where
  toFun v j := ∑ i, v i * P i j
  map_add' v w := by
    ext j
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' r v := by
    ext j
    simp [mul_assoc, Finset.mul_sum]

private theorem sum_sq_combination (P : I → J → ℝ) (v : I → ℝ) :
    (∑ j, (rowCombination P v j)^2) =
      ∑ a, ∑ b, v a * v b * (∑ j, P a j * P b j) := by
  classical
  simp only [rowCombination, LinearMap.coe_mk, AddHom.coe_mk, pow_two, Finset.mul_sum]
  calc
    _ = ∑ j, ∑ b, ∑ a, (v a * P a j) * (v b * P b j) := by
      simp only [Finset.sum_mul]
    _ = ∑ b, ∑ j, ∑ a, (v a * P a j) * (v b * P b j) := Finset.sum_comm
    _ = ∑ b, ∑ a, ∑ j, (v a * P a j) * (v b * P b j) := by
      apply Finset.sum_congr rfl
      intro b _
      exact Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ j, (v a * P a j) * (v b * P b j) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem signedRows_support (P : I → J → ℝ) (Q : I → K → ℝ) (d v : I → ℝ)
    [DecidableEq I] (hd : ∀ i, 0 ≤ d i)
    (hGram : ∀ a b, (∑ j, P a j * P b j) - (∑ j, Q a j * Q b j) =
      if a = b then d a else 0)
    (hP : rowCombination P v = 0) :
    (∀ i, 0 < d i → v i = 0) ∧ rowCombination Q v = 0 := by
  have hSum :
      (∑ j, (rowCombination P v j)^2) - (∑ j, (rowCombination Q v j)^2) =
        ∑ i, d i * (v i)^2 := by
    rw [sum_sq_combination, sum_sq_combination, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_sub_distrib]
    simp only [← mul_sub, hGram, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  have h := signedDiagonal_support d v (rowCombination Q v) hd (by simpa [hP] using hSum.symm)
  exact ⟨h.1, funext h.2⟩

omit [Fintype J] in
theorem card_le_rank_add_of_supported_kernel {Z : Type*} [Fintype Z]
    (f : (I → ℝ) →ₗ[ℝ] (J → ℝ)) (index : Z → I)
    (hs : ∀ (v : I → ℝ), f v = 0 → ∀ i, (∀ z, index z ≠ i) → v i = 0) :
    Fintype.card I ≤ Module.finrank ℝ (LinearMap.range f) + Fintype.card Z := by
  let restrict : (I → ℝ) →ₗ[ℝ] (Z → ℝ) :=
    LinearMap.pi fun z => LinearMap.proj (index z)
  have hInjective : Function.Injective (restrict.comp f.ker.subtype) := by
    intro u v he
    apply Subtype.ext
    funext i
    by_cases hi : ∃ z, index z = i
    · obtain ⟨z, rfl⟩ := hi
      exact congrFun he z
    · have hz j : index j ≠ i := fun hj => hi ⟨j, hj⟩
      exact (hs u u.property i hz).trans (hs v v.property i hz).symm
  have hk := LinearMap.finrank_le_finrank_of_injective hInjective
  simp only [Module.finrank_pi, Module.finrank_self, mul_one] at hk
  have hr := f.finrank_range_add_finrank_ker
  simp only [Module.finrank_pi, Module.finrank_self, mul_one] at hr
  omega

omit [Fintype J] in
theorem card_le_rank_add_restricted_nullity {Z : Type*} [Fintype Z]
    (f : (I → ℝ) →ₗ[ℝ] (J → ℝ))
    (restrict : (I → ℝ) →ₗ[ℝ] (Z → ℝ))
    (extend : (Z → ℝ) →ₗ[ℝ] (I → ℝ))
    (hs : ∀ v : LinearMap.ker f, extend (restrict v.val) = v.val) :
    Fintype.card I ≤ Module.finrank ℝ (LinearMap.range f) + Module.finrank ℝ (LinearMap.ker (f.comp extend)) := by
  let toRestricted : LinearMap.ker f →ₗ[ℝ] (LinearMap.ker (f.comp extend)) :=
    (restrict.comp (LinearMap.ker f).subtype).codRestrict _ (fun v => by
      apply LinearMap.mem_ker.mpr
      change f (extend (restrict v.val)) = 0
      rw [hs v]
      exact LinearMap.mem_ker.mp v.property)
  have hinj : Function.Injective toRestricted := by
    intro u v he
    have hr : restrict u.val = restrict v.val := congrArg Subtype.val he
    exact Subtype.ext (calc
      u.val = extend (restrict u.val) := (hs u).symm
      _ = extend (restrict v.val) := congrArg extend hr
      _ = v.val := hs v)
  have hk := LinearMap.finrank_le_finrank_of_injective hinj
  have hr := f.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at hr
  omega

end

theorem contained_and (t a b : Nat) :
    contained t (a &&& b) = (contained t a && contained t b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, contained, beq_iff_eq]
  constructor
  · intro h
    constructor <;> apply Nat.eq_of_testBit_eq <;> intro i <;> simp only [Nat.testBit_and]
    all_goals
      have hi := congrArg (fun x : Nat => x.testBit i) h
      simp only [Nat.testBit_and] at hi
      cases ht : t.testBit i <;> cases ha : a.testBit i <;> cases hb : b.testBit i <;>
        simp_all
  · rintro ⟨ha, hb⟩
    rw [← Nat.and_assoc, ha, hb]

def incidenceRow (a t : Nat) : ℝ := if contained t a then 1 else 0

theorem incidenceRow_product (t a b : Nat) :
    incidenceRow a t * incidenceRow b t = incidenceRow (a &&& b) t := by
  cases ha : contained t a <;> cases hb : contained t b <;>
    simp [incidenceRow, contained_and, ha, hb]

def incidenceKernel (P Q : List Nat) (a : Nat) : ℝ :=
  (∑ j : Fin P.length, incidenceRow a (P.get j)) -
  (∑ j : Fin Q.length, incidenceRow a (Q.get j))

theorem valid_incidence_support {n : Nat} {F : Finset Nat} (hv : Valid n F) (P Q : List Nat)
    (hdiag : ∀ a ∈ F, 0 ≤ incidenceKernel P Q a)
    (hzero : ∀ a < 2^n, isAP n a = true → incidenceKernel P Q a = 0)
    (v : F → ℝ)
    (hP : rowCombination (fun (a : F) (j : Fin P.length) => incidenceRow a.val (P.get j)) v = 0) :
    (∀ a : F, 0 < incidenceKernel P Q a.val → v a = 0) ∧
    rowCombination (fun (a : F) (j : Fin Q.length) => incidenceRow a.val (Q.get j)) v = 0 := by
  refine signedRows_support _ _ (fun a : F => incidenceKernel P Q a.val) v
    (fun a => hdiag a.val a.property) ?_ hP
  intro a b
  simp only [incidenceRow_product]
  change incidenceKernel P Q (a.val &&& b.val) = _
  split
  · rename_i h
    subst b
    simp
  · rename_i h
    exact hzero _ (lt_of_le_of_lt Nat.and_le_left (hv.1 a.val a.property).2)
      (hv.2 a.val a.property b.val b.property (fun e => h (Subtype.ext e)))

end Erdos272
