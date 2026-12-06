import N15.Rank
import N15.Rows

open scoped BigOperators

namespace Erdos272.N15

def featureBasis : Finset Nat := (positiveFeatures ++ negativeFeatures).toFinset

def oddMasks : List Nat := apMasks 15 5 ++ apMasks 15 9

def oddParameters : List (Nat × Nat × Nat) :=
  [2, 4].flatMap fun h => (List.range 15).flatMap fun a =>
    ((List.range 15).filter fun d => decide (0 < d ∧ a + 2*h*d < 15)).map fun d => (a, d, h)

def oddMask (p : Nat × Nat × Nat) : Nat := apMask p.1 p.2.1 (2*p.2.2+1)

private theorem oddParameters_masks : (oddParameters.map oddMask).toFinset = oddMasks.toFinset := by
  native_decide

private theorem oddParameters_valid : ∀ p ∈ oddParameters,
    (p.2.2 = 2 ∨ p.2.2 = 4) ∧ 0 < p.2.1 ∧ p.1 + 2*p.2.2*p.2.1 < 15 := by
  native_decide

def termCoefficient (terms : List (Nat × Int)) (b : Nat) : Int :=
  (terms.map fun p => if b = p.1 then p.2 else 0).sum

def rowCoefficient (s b : Nat) : Int :=
  if s ∈ featureBasis then if s = b then 1 else 0
  else match oddParameters.find? (fun p => oddMask p == s) with
    | some (a, d, h) => termCoefficient (expansionTerms a d h) b
    | none => 0

theorem sum_termCoefficient {B : Finset Nat} (terms : List (Nat × Int))
    (hterms : ∀ p ∈ terms, p.1 ∈ B) (f : Nat → ℝ) :
    ∑ b ∈ B, (termCoefficient terms b : ℝ) * f b =
      (terms.map fun p => (p.2 : ℝ) * f p.1).sum := by
  induction terms with
  | nil => simp [termCoefficient]
  | cons p rest ih =>
    have hp := hterms p (by simp)
    have hrest := ih (fun q hq => hterms q (List.mem_cons_of_mem _ hq))
    have hterm (b : Nat) :
        (termCoefficient (p :: rest) b : ℝ) * f b =
          (if b = p.1 then (p.2 : ℝ) * f p.1 else 0) +
            (termCoefficient rest b : ℝ) * f b := by
      by_cases hb : b = p.1
      · subst b
        simp [termCoefficient, add_mul]
      · simp [termCoefficient, hb]
    simp only [List.map_cons, List.sum_cons]
    rw [Finset.sum_congr rfl (fun b _ => hterm b), Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hp, hrest]

theorem rowCoefficient_diagonal {s b : Nat} (hs : s ∈ featureBasis) :
    (rowCoefficient s b : ℝ) = if s = b then 1 else 0 := by
  rw [rowCoefficient, if_pos hs]
  split <;> simp_all

theorem rowCoefficient_substitution {s t : Nat} (hs : s ∈ featureBasis ∨ s ∈ oddMasks)
    (ht : t ∈ featureBasis) :
    incidenceRow s t = ∑ b ∈ featureBasis, (rowCoefficient s b : ℝ) * incidenceRow b t := by
  by_cases h : s ∈ featureBasis
  · simp only [rowCoefficient_diagonal h]
    have he (b : Nat) : (if s = b then 1 else 0 : ℝ) * incidenceRow b t =
        if b = s then incidenceRow s t else 0 := by
      by_cases hb : b = s
      · simp [hb]
      · simp [hb, Ne.symm hb]
    rw [Finset.sum_congr rfl (fun b _ => he b), Finset.sum_ite_eq', if_pos h]
  · have ho := hs.resolve_left h
    have hm : s ∈ oddParameters.map oddMask := List.mem_toFinset.mp
      (oddParameters_masks.symm ▸ List.mem_toFinset.mpr ho)
    obtain ⟨p, hp, he⟩ := List.mem_map.mp hm
    have hfind : (oddParameters.find? (fun p => oddMask p == s)).isSome :=
      List.find?_isSome.mpr ⟨p, hp, beq_iff_eq.mpr he⟩
    obtain ⟨⟨a, d, k⟩, hget⟩ := Option.isSome_iff_exists.mp hfind
    have hmem := List.mem_of_find?_eq_some hget
    have hm' : (oddMask (a, d, k) == s) = true :=
      List.find?_some (p := fun p => oddMask p == s) hget
    have hmask := beq_iff_eq.mp hm'
    obtain ⟨hh, hd, hb⟩ := oddParameters_valid (a, d, k) hmem
    have hr := ap_row_expansion (a := a) (d := d) (h := k) hh hd hb (List.mem_toFinset.mp ht)
    have hf : ∀ q ∈ expansionTerms a d k, q.1 ∈ featureBasis :=
      fun q hq => List.mem_toFinset.mpr (expansion_terms_in_features hh hd hb hq)
    simp only [rowCoefficient, if_neg h, hget]
    rw [sum_termCoefficient _ hf]
    exact hmask ▸ hr

theorem ap_coordinate_cancellation {F : Finset Nat} (hcores : (coveredSeven F).card ≤ 3)
    (w : Nat → ℝ)
    (hdep : ∀ t ∈ featureBasis, ∑ s ∈ F.filter (fun s => isAP 15 s = true), w s * incidenceRow s t = 0) :
    ∀ b ∈ featureBasis,
      ∑ s ∈ F.filter (fun s => isAP 15 s = true), w s * (rowCoefficient s b : ℝ) = 0 := by
  refine (substituted_dependence_iff _ featureBasis w
    (fun s b => (rowCoefficient s b : ℝ)) ?_).mp hdep
  intro s hs t ht
  obtain ⟨hsF, hsAP⟩ := Finset.mem_filter.mp hs
  exact rowCoefficient_substitution (ap_member_basis_or_five_nine hsF hsAP hcores) ht

end Erdos272.N15

#print axioms Erdos272.N15.rowCoefficient_substitution
#print axioms Erdos272.N15.ap_coordinate_cancellation
