import Nonstarred.Cutoff820.GenuineStock

namespace Erdos272.Nonstarred.Cutoff820

open Finset

/-- If no residue meets every member, that step contributes no genuine progressions. -/
theorem no_genuine_ap_at_uncovered_step {n d : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F) (hd : 0 < d)
    (hmiss : ∀ r < d, ∃ B ∈ F, ∀ x ∈ B, x % d ≠ r)
    {A : Finset ℕ} (hA : A ∈ F) (hstep : APWithStep A d) : False := by
  obtain ⟨a,k,_,hrep⟩ := hstep
  obtain ⟨B,hB,hmissB⟩ := hmiss (a % d) (Nat.mod_lt _ hd)
  have hmeet : (A ∩ B).Nonempty := by
    by_cases h : A = B
    · rw [h,inter_self]
      exact nonempty_iff_ne_empty.mpr (hF.1.2 B hB)
    · exact nonempty_iff_ne_empty.mpr
        (nonemptyAP_ne_empty (hF.1.1.2 A hA B hB h))
  obtain ⟨x,hx⟩ := hmeet
  obtain ⟨hxA,hxB⟩ := mem_inter.mp hx
  obtain ⟨i,_,rfl⟩ := (hrep x).mp hxA
  exact hmissB _ hxB (by simp [Nat.add_mul_mod_self_right])

/-- Each step with an uncovered residue system saves its whole contribution to the stock bound. -/
theorem genuine_stock_saves_uncovered_steps {n : ℕ} {F S : Finset (Finset ℕ)}
    {D : Finset ℕ} (hF : Admissible n F) (hSF : S ⊆ F)
    (hS : ∀ A ∈ S, 3 ≤ A.card ∧ NonemptyAP A)
    (hD : D ⊆ Icc 1 ((n-1)/2))
    (hmiss : ∀ d ∈ D, ∀ r < d, ∃ B ∈ F, ∀ x ∈ B, x % d ≠ r) :
    S.card + (∑ d ∈ D, (((n-1)/d+2)^2/4-3)) ≤ genuineStock n := by
  let saving d := if d ∈ D then (((n-1)/d+2)^2/4-3) else 0
  have h := genuine_ap_stock_bound_with_savings (saving := saving) hF hSF hS (by
    intro d hd T hTS hT
    by_cases hdD : d ∈ D
    · have hT0 : T = ∅ := not_nonempty_iff_eq_empty.mp (fun hne => by
        obtain ⟨A,hA⟩ := hne
        exact no_genuine_ap_at_uncovered_step hF (mem_Icc.mp hd).1 (hmiss d hdD)
          (hSF (hTS hA)) (hT A hA).2)
      simp [hT0,saving,hdD]
    · simpa [saving,hdD] using fixed_step_genuine_stock hF (hTS.trans hSF) (mem_Icc.mp hd).1 hT)
  have hs : (∑ d ∈ Icc 1 ((n-1)/2), saving d) = ∑ d ∈ D, (((n-1)/d+2)^2/4-3) := by
    symm
    calc
      _ = ∑ d ∈ D, saving d := sum_congr rfl (fun d hd => by simp [saving,hd])
      _ = _ := sum_subset hD (fun d _ hdD => by simp [saving,hdD])
  rwa [hs] at h

/-- A subfamily with empty total intersection and span less than a step
cannot meet any genuine progression of that step in every member. -/
theorem uncovered_residues_of_short_span {d l u : ℕ} {F T : Finset (Finset ℕ)}
    (hTF : T ⊆ F) (hne : T.Nonempty)
    (hspan : u-l < d) (hT : ∀ A ∈ T, A ⊆ Icc l u)
    (hinter : ¬ ∃ x, ∀ A ∈ T, x ∈ A) :
    ∀ r < d, ∃ B ∈ F, ∀ x ∈ B, x % d ≠ r := by
  intro r _
  by_contra! hmiss
  obtain ⟨A,hA⟩ := hne
  obtain ⟨x,hx,hxr⟩ := hmiss A (hTF hA)
  apply hinter
  refine ⟨x,fun C hC => ?_⟩
  obtain ⟨y,hy,hyr⟩ := hmiss C (hTF hC)
  have hx' := mem_Icc.mp (hT A hA hx)
  have hy' := mem_Icc.mp (hT C hC hy)
  have hd := Nat.mod_add_div x d
  have he := Nat.mod_add_div y d
  by_cases hxy : x/d ≤ y/d
  · by_cases hq : x/d = y/d
    · have heq := congrArg (d * ·) hq
      have h : x = y := by omega
      exact h ▸ hy
    · have hmul := Nat.mul_le_mul_left d (show x/d+1 ≤ y/d by omega)
      rw [Nat.mul_add,Nat.mul_one] at hmul
      omega
  · have hmul := Nat.mul_le_mul_left d (show y/d+1 ≤ x/d by omega)
    rw [Nat.mul_add,Nat.mul_one] at hmul
    omega

#print axioms no_genuine_ap_at_uncovered_step
#print axioms genuine_stock_saves_uncovered_steps
#print axioms uncovered_residues_of_short_span

end Erdos272.Nonstarred.Cutoff820
