import Optional.ExpansionRows
import Optional.CoreRules

open scoped BigOperators

namespace Erdos272

private def subcores (n s : Nat) : Finset Nat :=
  (apMasks n 7).toFinset.filter fun p => contained p s = true

private def rowClassification (n s : Nat) : Prop :=
  s ∈ (fullFeatures n).toFinset ∨
    (∃ a d : Fin n, ∃ h : Fin 5, (h.val = 2 ∨ h.val = 4) ∧ 0 < d.val ∧
      a.val + 2*h.val*d.val < n ∧ s = apMask a.val d.val (2*h.val+1)) ∨
    4 ≤ (subcores n s).card

private instance (n s : Nat) : Decidable (rowClassification n s) := by
  unfold rowClassification
  infer_instance

private theorem classify13 : ∀ s ∈ (allAPs 13).toFinset, rowClassification 13 s := by
  native_decide

private theorem classify14 : ∀ s ∈ (allAPs 14).toFinset, rowClassification 14 s := by
  native_decide

structure APExpansion where
  start : Nat
  step : Nat
  half : Nat

def APExpansion.mask (r : APExpansion) : Nat := apMask r.start r.step (2*r.half+1)

def APExpansion.fits (n : Nat) (r : APExpansion) : Bool :=
  decide ((r.half = 2 ∨ r.half = 4) ∧ 0 < r.step ∧ r.start + 2*r.half*r.step < n)

def expansions (n : Nat) : List APExpansion :=
  (([2,4] : List Nat).flatMap fun h =>
    (List.range n).flatMap fun a =>
      (List.range n).map fun d => ⟨a, d, h⟩).filter (APExpansion.fits n)

def oddMasks (n : Nat) : List Nat :=
  (expansions n).map APExpansion.mask

def expansionAt (n s : Nat) : Option APExpansion :=
  (expansions n).find? (fun r => r.mask == s)

def basisCoefficient (n s b : Nat) : Int :=
  if (fullFeatures n).contains s then
    if s = b then 1 else 0
  else match expansionAt n s with
    | none => 0
    | some r => expansionCoefficient r.start r.step r.half b

private theorem exists_expansion {n : Nat} {F : Finset Nat} {s : Nat}
    (hn : n = 13 ∨ n = 14) (hf : ¬ Four n F)
    (hs : s ∈ F) (ha : isAP n s = true) (hb : s ∉ (fullFeatures n).toFinset) :
    s ∈ oddMasks n := by
  have hc : rowClassification n s := by
    have hm : s ∈ (allAPs n).toFinset := List.mem_toFinset.mpr (List.contains_iff_mem.mp ha)
    rcases hn with rfl | rfl
    · exact classify13 s hm
    · exact classify14 s hm
  rcases hc with hc | ⟨a, d, h, hh, hd, hbound, rfl⟩ | hcore
  · exact (hb hc).elim
  · unfold oddMasks
    refine List.mem_map.mpr ⟨⟨a, d, h⟩, ?_, rfl⟩
    exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨h.val, by simpa using hh,
      List.mem_flatMap.mpr ⟨a.val, List.mem_range.mpr a.isLt, List.mem_map.mpr
        ⟨d.val, List.mem_range.mpr d.isLt, rfl⟩⟩⟩, by simp [APExpansion.fits, hh, hd, hbound]⟩
  · have hsub : subcores n s ⊆ covered7 n F := by
      intro p hp
      obtain ⟨hp7, hps⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hp7, s, hs, hps⟩
    exact (hf (hcore.trans (Finset.card_le_card hsub))).elim

theorem ap_mem_basis_or_odd {n : Nat} {F : Finset Nat} {s : Nat}
    (hn : n = 13 ∨ n = 14) (hf : ¬ Four n F) (hs : s ∈ F) (ha : isAP n s = true) :
    s ∈ (fullFeatures n).toFinset ∨ s ∈ oddMasks n := by
  by_cases hb : s ∈ (fullFeatures n).toFinset
  · exact Or.inl hb
  · exact Or.inr (exists_expansion hn hf hs ha hb)

theorem basisCoefficient_substitution {n : Nat} {F : Finset Nat} {s t : Nat}
    (hn : n = 13 ∨ n = 14) (hf : ¬ Four n F) (hs : s ∈ F) (ha : isAP n s = true)
    (ht : t ∈ (fullFeatures n).toFinset) :
    incidenceRow s t = ∑ b ∈ (fullFeatures n).toFinset, (basisCoefficient n s b : ℝ) * incidenceRow b t := by
  by_cases hb : s ∈ (fullFeatures n).toFinset
  · have hc : (fullFeatures n).contains s = true := List.contains_iff_mem.mpr (List.mem_toFinset.mp hb)
    simp [basisCoefficient, List.mem_toFinset.mp hb, apply_ite, ite_mul, Finset.sum_ite_eq', hb]
  · have hc : (fullFeatures n).contains s = false := Bool.eq_false_iff.mpr
      (fun h => hb (List.mem_toFinset.mpr (List.contains_iff_mem.mp h)))
    have ho := exists_expansion hn hf hs ha hb
    obtain ⟨r, hr, heq⟩ := List.mem_map.mp ho
    cases he : expansionAt n s with
    | none =>
      exact ((List.find?_eq_none.mp he) r hr (by simp [heq])).elim
    | some p =>
      have hmask : p.mask = s := beq_iff_eq.mp (List.find?_some (p := fun r : APExpansion => r.mask == s) he)
      have hfit := (List.mem_filter.mp (List.mem_of_find?_eq_some he)).2
      simp only [APExpansion.fits, decide_eq_true_eq] at hfit
      have hrow := expansion_in_feature_coordinates hn hfit.1 hfit.2.1 hfit.2.2 ht
      change incidenceRow p.mask t = _ at hrow
      rw [hmask] at hrow
      simpa only [basisCoefficient, hc, Bool.false_eq_true, if_false, he] using hrow

theorem ap_row_substitution {n : Nat} {F : Finset Nat} (hn : n = 13 ∨ n = 14) (hf : ¬ Four n F) :
    ∃ e : Nat → Nat → ℝ,
      ∀ s ∈ F, isAP n s = true → ∀ t ∈ (fullFeatures n).toFinset,
        incidenceRow s t = ∑ b ∈ (fullFeatures n).toFinset, e s b * incidenceRow b t := by
  exact ⟨fun s b => basisCoefficient n s b, fun _ hs ha _ ht =>
    basisCoefficient_substitution hn hf hs ha ht⟩

theorem ap_dependence_coordinate_equations {n : Nat} {F : Finset Nat}
    (hn : n = 13 ∨ n = 14) (hf : ¬ Four n F) :
    ∃ e : Nat → Nat → ℝ, ∀ w : Nat → ℝ,
      (∀ t ∈ (fullFeatures n).toFinset,
        ∑ s ∈ F.filter (fun s => isAP n s = true), w s * incidenceRow s t = 0) ↔
      ∀ b ∈ (fullFeatures n).toFinset,
        ∑ s ∈ F.filter (fun s => isAP n s = true), w s * e s b = 0 := by
  obtain ⟨e, he⟩ := ap_row_substitution hn hf
  exact ⟨e, fun w => substituted_dependence_iff _ _ w e (fun s hs =>
    he s (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp hs).2)⟩

end Erdos272
