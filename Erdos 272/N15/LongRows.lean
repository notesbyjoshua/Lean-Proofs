import N15.Coordinates

open scoped BigOperators

namespace Erdos272.N15

def longMasks : List Nat := apMasks 15 10 ++ apMasks 15 13

private def descendingFeatures : List Nat :=
  (positiveFeatures ++ negativeFeatures).mergeSort fun a b => decide (b ≤ a)

private def entry (a t : Nat) : Int := if contained t a then 1 else 0

private def rowSum (terms : List (Nat × Int)) (t : Nat) : Int :=
  (terms.map fun (b, c) => c * entry b t).sum

/-- Larger masks come first, so a new coefficient only fills a coordinate left by larger masks. -/
def longExpansion (s : Nat) : List (Nat × Int) :=
  descendingFeatures.foldl (fun terms t =>
    let c := entry s t - rowSum terms t
    if c = 0 then terms else (t, c) :: terms) []

set_option maxHeartbeats 0 in
private theorem longExpansion_checked : ∀ s ∈ longMasks,
    let terms := longExpansion s
    (∀ p ∈ terms, p.1 ∈ featureBasis) ∧
      ∀ t ∈ featureBasis, entry s t = rowSum terms t := by native_decide

private theorem allAP_in_coordinates :
    ∀ s ∈ allAPs 15, s ∈ featureBasis ∨ s ∈ oddMasks ∨ s ∈ longMasks := by
  native_decide

private theorem longMasks_disjoint_basis :
    ∀ s ∈ longMasks, s ∉ featureBasis := by native_decide

def fullRowCoefficient (s b : Nat) : Int :=
  if s ∈ longMasks then termCoefficient (longExpansion s) b else rowCoefficient s b

theorem fullRowCoefficient_diagonal {s b : Nat} (hs : s ∈ featureBasis) :
    (fullRowCoefficient s b : ℝ) = if s = b then 1 else 0 := by
  rw [fullRowCoefficient, if_neg (fun h => longMasks_disjoint_basis s h hs)]
  exact rowCoefficient_diagonal hs

theorem fullRowCoefficient_substitution {s t : Nat} (hs : isAP 15 s = true) (ht : t ∈ featureBasis) :
    incidenceRow s t = ∑ b ∈ featureBasis, (fullRowCoefficient s b : ℝ) * incidenceRow b t := by
  by_cases hl : s ∈ longMasks
  · obtain ⟨hb, he⟩ := longExpansion_checked s hl
    simp only [fullRowCoefficient, if_pos hl]
    rw [sum_termCoefficient _ hb]
    have hcast (a : Nat) : (entry a t : ℝ) = incidenceRow a t := by
      by_cases h : contained t a <;> simp [entry, incidenceRow, h]
    simpa only [rowSum, Int.cast_list_sum, List.map_map, Function.comp_def, Prod.eta,
      Int.cast_mul, hcast] using congrArg (fun x : Int => (x : ℝ)) (he t ht)
  · simp only [fullRowCoefficient, if_neg hl]
    have hh := allAP_in_coordinates s (List.contains_iff_mem.mp hs)
    exact rowCoefficient_substitution (hh.imp id (fun h => h.resolve_right hl)) ht

theorem full_ap_coordinate_cancellation (F : Finset Nat) (w : Nat → ℝ)
    (hdep : ∀ t ∈ featureBasis, ∑ s ∈ F.filter (fun s => isAP 15 s = true), w s * incidenceRow s t = 0) :
    ∀ b ∈ featureBasis,
      ∑ s ∈ F.filter (fun s => isAP 15 s = true), w s * (fullRowCoefficient s b : ℝ) = 0 := by
  refine (substituted_dependence_iff _ featureBasis w
    (fun s b => (fullRowCoefficient s b : ℝ)) ?_).mp hdep
  exact fun s hs t ht => fullRowCoefficient_substitution (Finset.mem_filter.mp hs).2 ht

end Erdos272.N15

#print axioms Erdos272.N15.fullRowCoefficient_substitution
#print axioms Erdos272.N15.full_ap_coordinate_cancellation
