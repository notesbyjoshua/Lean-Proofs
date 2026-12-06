import Optional.SetStatement

namespace Erdos272.N15

private def steps : List Nat := [1, 2, 3]

private def removedTriples : List Nat := steps.flatMap fun d =>
  [2^(6 - 2*d) + 2^6 + 2^(6 + d), 2^(6 - d) + 2^6 + 2^(6 + 2*d)]

private def addedProgressions : List Nat := steps.flatMap fun d =>
  [apMask (6 - 2*d) d 5, apMask (6 - 2*d) d 4, apMask (6 - d) d 4]

def witnessMasks : List Nat :=
  ((List.range (2^15)).filter fun a =>
    contained (2^6) a && decide (setSize 15 a ≤ 3) && !removedTriples.contains a) ++ addedProgressions

private def checkWitness : Bool :=
  let table := apLookup 15
  witnessMasks.all (fun a => decide (0 < a ∧ a < 2^15)) &&
    witnessMasks.all (fun a => witnessMasks.all (fun b => a == b || apFromTable 15 table (a &&& b)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkWitness_ok : checkWitness = true := by native_decide

theorem witness_valid : Valid 15 witnessMasks.toFinset := by
  have h := checkWitness_ok
  simp only [checkWitness, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, beq_iff_eq, apFromTable_eq] at h
  refine ⟨fun a ha => h.1 a (List.mem_toFinset.mp ha), ?_⟩
  intro a ha b hb hab
  exact (h.2 a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb)).resolve_left hab

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness_card : witnessMasks.toFinset.card = 109 := by native_decide

theorem lower15 : ∃ F : Finset (Finset Nat), SetValid 15 F ∧ F.card = 109 :=
  ⟨_, (numberedFamily_valid witness_valid).1, (numberedFamily_card witness_valid).trans witness_card⟩

end Erdos272.N15

#print axioms Erdos272.N15.lower15
