import N15.RankDeficit

open scoped BigOperators

namespace Erdos272.N15

section
variable {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]

noncomputable def directionMoment (P : I → J → ℝ) (d : I → ℝ) (U : L → J → ℝ) (i k : L) : ℝ :=
  ∑ a, directionValue P (U i) a * directionValue P (U k) a / d a

noncomputable def residualEntry (P : I → J → ℝ) (d : I → ℝ) (U : L → J → ℝ) (i k : L) : ℝ :=
  (∑ j, U i j * U k j) - directionMoment P d U i k

omit [Fintype I] in
private theorem directionValue_combination (P : I → J → ℝ) (U : L → J → ℝ) (x : L → ℝ)
    (a : I) :
    directionValue P (rowCombination U x) a =
      rowCombination (fun i a => directionValue P (U i) a) x a := by
  simp only [directionValue, rowCombination, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem weighted_combination_energy (B : L → I → ℝ) (x : L → ℝ) (d : I → ℝ) :
    (∑ a, (rowCombination B x a)^2 / d a) =
      ∑ i, ∑ k, x i * x k * (∑ a, B i a * B k a / d a) := by
  simp only [rowCombination, LinearMap.coe_mk, AddHom.coe_mk, pow_two, div_eq_mul_inv,
    Finset.mul_sum, Finset.sum_mul]
  calc
    _ = ∑ a, ∑ k, ∑ i, (x i * B i a) * (x k * B k a) * (d a)⁻¹ := rfl
    _ = ∑ k, ∑ a, ∑ i, (x i * B i a) * (x k * B k a) * (d a)⁻¹ := Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ a, (x i * B i a) * (x k * B k a) * (d a)⁻¹ :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ a, (x i * B i a) * (x k * B k a) * (d a)⁻¹ := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring

theorem residual_quadratic (P : I → J → ℝ) (d : I → ℝ) (U : L → J → ℝ) (x : L → ℝ) :
    (∑ j, (rowCombination U x j)^2) - (∑ a, (directionValue P (rowCombination U x) a)^2 / d a) =
      ∑ i, ∑ k, x i * x k * residualEntry P d U i k := by
  simp only [directionValue_combination, combination_energy, weighted_combination_energy,
    residualEntry, mul_sub, Finset.sum_sub_distrib, directionMoment]

omit [Fintype I] [Fintype J] in
theorem comparison_quadratic_le [DecidableEq L] (D : L → L → ℝ)
    (l : L → ℝ) (c : L → L → ℝ) (x : L → ℝ)
    (hl : ∀ i, l i ≤ D i i) (hc : ∀ i k, i ≠ k → |D i k| ≤ c i k) :
    (∑ i, ∑ k, |x i| * |x k| * (if i = k then l i else -c i k)) ≤
      ∑ i, ∑ k, x i * x k * D i k := by
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro k _
  by_cases he : i = k
  · subst k
    rw [if_pos rfl, ← abs_mul, abs_of_nonneg (mul_self_nonneg (x i))]
    exact mul_le_mul_of_nonneg_left (hl i) (mul_self_nonneg _)
  · rw [if_neg he]
    calc
      _ ≤ -( |x i| * |x k| * |D i k| ) := by
        have hn := mul_le_mul_of_nonneg_left (hc i k he) (mul_nonneg (abs_nonneg (x i)) (abs_nonneg (x k)))
        rw [mul_neg]
        exact neg_le_neg hn
      _ = -|x i * x k * D i k| := by simp only [abs_mul]
      _ ≤ _ := neg_abs_le _

/-- An entrywise envelope can supply the positive-definite restriction for the rank budget. -/
theorem rank_deficit_of_comparison [DecidableEq L] (P : I → J → ℝ) (d : I → ℝ)
    (U : L → J → ℝ) (budget : Nat) (l : L → ℝ) (c : L → L → ℝ)
    (hbudget : Fintype.card J ≤ Module.finrank ℝ (LinearMap.range (rowCombination P)) + budget)
    (hd : ∀ a, 0 ≤ d a)
    (henergy : ∀ z : I → ℝ, ∑ a, d a * (z a)^2 ≤ ∑ j, (rowCombination P z j)^2)
    (hzero : ∀ i a, d a = 0 → directionValue P (U i) a = 0)
    (hl : ∀ i, l i ≤ residualEntry P d U i i)
    (hc : ∀ i k, i ≠ k → |residualEntry P d U i k| ≤ c i k)
    (hpositive : ∀ x : L → ℝ, x ≠ 0 →
      0 < ∑ i, ∑ k, |x i| * |x k| * (if i = k then l i else -c i k)) :
    Fintype.card L ≤ budget := by
  refine rank_deficit_directions_bound P d U budget hbudget hd henergy hzero ?_
  intro x hx
  apply sub_pos.mp
  rw [residual_quadratic]
  exact (hpositive x hx).trans_le (comparison_quadratic_le _ l c x hl hc)

end

private theorem contained_union (a b s : Nat) :
    contained (a ||| b) s = (contained a s && contained b s) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, contained, beq_iff_eq]
  constructor
  · intro h
    constructor <;> apply Nat.eq_of_testBit_eq <;> intro i <;> simp only [Nat.testBit_and]
    all_goals
      have hi := congrArg (fun x => x.testBit i) h
      simp only [Nat.testBit_and, Nat.testBit_or] at hi
      cases ha : a.testBit i <;> cases hb : b.testBit i <;> cases hs : s.testBit i <;> simp_all
  · rintro ⟨ha, hb⟩
    rw [Nat.and_comm (a ||| b) s, Nat.and_or_distrib_left, Nat.and_comm s a, Nat.and_comm s b, ha, hb]

private theorem incidence_union (s a b : Nat) :
    incidenceRow s (a ||| b) = incidenceRow s a * incidenceRow s b := by
  cases ha : contained a s <;> cases hb : contained b s <;>
    simp [incidenceRow, contained_union, ha, hb]

/-- A rectangle direction is supported exactly where both opposite point differences are nonzero. -/
theorem rectangle_incidence_support (s a b c d : Nat) :
    (incidenceRow s (a ||| b) + incidenceRow s (c ||| d) -
      incidenceRow s (a ||| c) - incidenceRow s (b ||| d) ≠ 0) ↔
      incidenceRow s a ≠ incidenceRow s d ∧ incidenceRow s b ≠ incidenceRow s c := by
  have he :
      incidenceRow s (a ||| b) + incidenceRow s (c ||| d) -
        incidenceRow s (a ||| c) - incidenceRow s (b ||| d) =
      (incidenceRow s a - incidenceRow s d) * (incidenceRow s b - incidenceRow s c) := by
    simp only [incidence_union]
    ring
  rw [he]
  simp only [ne_eq, mul_eq_zero, not_or, sub_eq_zero]

/-- Separate bounds for positive and negative cross-moments can retain cancellations. -/
theorem residual_interval_abs {g k lower upper : ℝ} (hl : -lower ≤ k) (hu : k ≤ upper) :
    |g-k| ≤ max |g+lower| |g-upper| := by
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (g-upper), le_max_right |g+lower| |g-upper|]
  · linarith [le_abs_self (g+lower), le_max_left |g+lower| |g-upper|]

/-- Per-class maxima bound the total selected weight on the candidate support. -/
theorem weighted_independent_cover {n r : Nat} (F : Finset Nat) (hv : Valid n F)
    (C : Fin r → Finset Nat) (weight : Nat → ℝ) (cap : Fin r → ℝ)
    (hcover : ∀ a ∈ F, ∃ i, a ∈ C i)
    (hind : ∀ i a b, a ∈ C i → b ∈ C i → a ≠ b → isAP n (a &&& b) = false)
    (hcap : ∀ i a, a ∈ F → a ∈ C i → weight a ≤ cap i)
    (hnonneg : ∀ i, 0 ≤ cap i) :
    ∑ a ∈ F, weight a ≤ ∑ i, cap i := by
  classical
  let f : F → Fin r := fun a => Classical.choose (hcover a.val a.property)
  have hm (a : F) : a.val ∈ C (f a) := Classical.choose_spec (hcover a.val a.property)
  have hi : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    by_contra hne
    have hb := hm b
    rw [← h] at hb
    have hf := hind (f a) a.val b.val (hm a) hb hne
    rw [hv.2 a.val a.property b.val b.property hne] at hf
    cases hf
  calc
    _ = ∑ a : F, weight a.val := by
      rw [← Finset.sum_attach]
      simp only [Finset.univ_eq_attach]
    _ ≤ ∑ a : F, cap (f a) := Finset.sum_le_sum fun a _ => hcap _ _ a.property (hm a)
    _ = ∑ i ∈ Finset.univ.image f, cap i := by
      rw [Finset.sum_image (fun _ _ _ _ h => hi h)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hnonneg i)

end Erdos272.N15

#print axioms Erdos272.N15.residual_quadratic
#print axioms Erdos272.N15.rank_deficit_of_comparison
#print axioms Erdos272.N15.rectangle_incidence_support

#print axioms Erdos272.N15.residual_interval_abs

#print axioms Erdos272.N15.weighted_independent_cover
