import Mathlib.Data.Finset.Max
import Nonstarred.Cutoff820.AllOrders.FiberSteps

/-! Fixed-start counting with zero-based coordinates in the ordinary union.
The start i and the ends in V i are relative to the least start. The set
T consists of selected interior labels, one per corresponding owner. -/
namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber
open Finset

variable {N n w F M j p ρ i u : ℕ} {T V : Finset ℕ} {R : ℕ → ℕ}

def ambiguous (T : Finset ℕ) (R : ℕ → ℕ) (w i : ℕ) :=
  T.filter fun x => i ≤ R x ∧ R x < i+w

theorem fixed_start (hT : T ⊆ range N) (hV : V ⊆ range N)
    (h₀ : ∀ e ∈ V, ∀ x ∈ T, e < x → i ≤ R x)
    (h₁ : ∀ e ∈ V, ∀ x ∈ T, x ≤ e → R x < i+w)
    (hu : ∀ e ∈ V, u ≤ ((range (e+1)) \ T).card) (hv : V.Nonempty) :
    V.card + T.card + u ≤ N+1+(ambiguous T R w i).card := by
  let e := V.min' hv
  have he : e ∈ V := min'_mem _ _
  let D := range (e+1) \ T
  let L := V.erase e \ T
  have sub : V.erase e ⊆ L ∪ ambiguous T R w i := by
    intro x hx
    obtain ⟨hne,hx'⟩ := mem_erase.mp hx
    by_cases ht : x ∈ T
    · have hlt : e < x := lt_of_le_of_ne (min'_le _ _ hx') (Ne.symm hne)
      exact mem_union_right _ (mem_filter.mpr ⟨ht,h₀ e he x ht hlt,h₁ x hx' x ht le_rfl⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,ht⟩)
  have ht := (card_le_card sub).trans (card_union_le _ _)
  rw [card_erase_of_mem he] at ht
  have hd : Disjoint D L := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    have hl := mem_range.mp (mem_sdiff.mp hx).1
    obtain ⟨hne,hv⟩ := mem_erase.mp (mem_sdiff.mp hy).1
    have he' : e ≤ x := min'_le _ _ hv
    omega
  have hsub : D ∪ L ⊆ range N \ T := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨hx,ho⟩ := mem_sdiff.mp h
      have := mem_range.mp hx
      have := mem_range.mp (hV he)
      exact mem_sdiff.mpr ⟨mem_range.mpr (by omega),ho⟩
    obtain ⟨hx,ho⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨hV (mem_erase.mp hx).2,ho⟩
  have hcap := card_le_card hsub
  rw [card_union_of_disjoint hd,card_sdiff hT,card_range] at hcap
  have ht' := card_le_card hT
  rw [card_range] at ht'
  have : u ≤ D.card := hu e he
  omega

theorem ambiguity_sum (T : Finset ℕ) (R : ℕ → ℕ) (w N : ℕ) :
    ∑ i ∈ range N, (ambiguous T R w i).card ≤ T.card*w := by
  have he (i : ℕ) : (ambiguous T R w i).card =
      ∑ x ∈ T, if i ≤ R x ∧ R x < i+w then 1 else 0 := by
    rw [← sum_filter,sum_const]
    exact (Nat.mul_one _).symm
  simp_rw [he]
  rw [sum_comm]
  have h (x : ℕ) : (∑ i ∈ range N, if i ≤ R x ∧ R x < i+w then 1 else 0) ≤ w := by
    rw [← sum_filter,sum_const]
    change _ * 1 ≤ w
    rw [Nat.mul_one]
    have sub : (range N).filter (fun i => i ≤ R x ∧ R x < i+w) ⊆
        Ico (R x+1-w) (R x+1) := by
      intro i hi
      have := (mem_filter.mp hi).2
      exact mem_Ico.mpr (by omega)
    have := card_le_card sub
    rw [Nat.card_Ico] at this
    omega
  have ht := sum_le_sum (s := T) (fun x _ => h x)
  rw [sum_const] at ht
  exact ht

theorem stair (a z : ℕ) : ∑ i ∈ range z, (a-i) ≤ tri a := by
  induction z generalizing a with
  | zero => simp
  | succ z ih =>
    rw [sum_range_succ']
    cases a with
    | zero => simp [tri]
    | succ a =>
      simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,tri_step]
      exact Nat.add_le_add_right (ih a) _

theorem far_sum {V : ℕ → Finset ℕ} (hT : T ⊆ range N) (hw : w+T.card ≤ N)
    (hN : N+ρ ≤ n) (hM : M+N ≤ F+T.card+n)
    (hv : ∀ i < N, V i ⊆ range N)
    (h₀ : ∀ i < N, ∀ e ∈ V i, ∀ x ∈ T, e < x → i ≤ R x)
    (h₁ : ∀ i < N, ∀ e ∈ V i, ∀ x ∈ T, x ≤ e → R x < i+w)
    (hu : ∀ i < N, ∀ e ∈ V i,
      (if i < w then w+1 else i+F) ≤ ((range (e+1)) \ T).card) :
    ∑ i ∈ range N, (V i).card ≤ w*(n-ρ-w)+tri (n+1-M-w) := by
  let f := fun i => if i < w then N-T.card-w else n+1-M-i
  have h (i) (hi : i ∈ range N) :
      (V i).card ≤ f i+(ambiguous T R w i).card := by
    have hi' := mem_range.mp hi
    rcases (V i).eq_empty_or_nonempty with h|h
    · simp [h]
    have ht := fixed_start hT (hv i hi') (h₀ i hi') (h₁ i hi') (hu i hi') h
    unfold f
    by_cases hlt : i < w <;> simp only [hlt,if_true,if_false] at ht ⊢ <;> omega
  have hsum := sum_le_sum h
  rw [sum_add_distrib] at hsum
  have hf : ∑ i ∈ range N, f i ≤ w*(N-T.card-w)+tri (n+1-M-w) := by
    rw [show N = w+(N-w) by omega, sum_range_add]
    have he : ∑ i ∈ range w, f i = w*(N-T.card-w) := by
      rw [sum_congr rfl (g := fun _ => N-T.card-w)
        (fun i hi => if_pos (mem_range.mp hi)),sum_const,card_range]
      rfl
    rw [he,show w+(N-w) = N by omega]
    apply Nat.add_le_add_left
    apply le_trans _ (stair (n+1-M-w) (N-w))
    apply sum_le_sum
    intro i _
    unfold f
    rw [if_neg (by omega : ¬w+i < w)]
    omega
  have ha := ambiguity_sum T R w N
  have hr : w*(N-T.card-w)+T.card*w ≤ w*(n-ρ-w) := by
    rw [mul_comm T.card,← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  omega

theorem far_inversion {z : ℕ} (h : p ≤ z + tri (n+1-M-w))
    (hj : z + tri j < p) : M ≤ n-w-j := by
  have hm : Monotone tri := by
    intro a b hab
    exact Nat.div_le_div_right (Nat.mul_le_mul hab (Nat.succ_le_succ hab))
  by_contra! hbad
  have := hm (show n+1-M-w ≤ j by omega)
  omega

end Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber
