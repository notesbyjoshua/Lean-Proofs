import Optional.Family

namespace Erdos272

/-- An executable check for a finite list of masks, including distinctness. -/
def validList (n : Nat) (F : List Nat) : Bool :=
  let table := apLookup n
  let rel := apFromTable n table
  decide (F.Nodup) &&
  F.all (fun a => decide (0 < a ∧ a < 2 ^ n)) &&
  F.all (fun a => F.all (fun b => (a == b) || rel (a &&& b)))

theorem valid_of_validList {n : Nat} {L : List Nat} (h : validList n L = true) :
    Valid n L.toFinset := by
  simp only [validList, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, apFromTable_eq] at h
  refine ⟨fun a ha => h.1.2 a (List.mem_toFinset.mp ha), ?_⟩
  intro a ha b hb hn
  exact (h.2 a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb)).resolve_left hn

/-- Explicit Szabo lower-bound witness. -/
def witnessMasks : List Nat :=
  [64, 65, 66, 68, 72, 80, 96, 192, 320, 576, 1088, 2112,
   4160, 67, 69, 73, 81, 97, 193, 321, 1089, 2113, 4161, 70,
   74, 82, 98, 194, 322, 578, 1090, 2114, 4162, 76, 84, 100,
   196, 580, 1092, 2116, 4164, 88, 104, 200, 328, 584, 1096, 2120,
   112, 336, 592, 2128, 4176, 224, 608, 1120, 2144, 4192, 448, 704,
   1216, 2240, 4288, 832, 1344, 2368, 4416, 1600, 2624, 4672, 3136, 5184,
   6208, 496, 480, 240, 1364, 1360, 340, 4681, 4680, 585]

def witness13 : Finset Nat := witnessMasks.toFinset

theorem witnessMasks_check : validList 13 witnessMasks = true := by
  native_decide

theorem lower13 : ∃ F : Finset Nat, Valid 13 F ∧ F.card = 82 := by
  refine ⟨witness13, ?_, ?_⟩
  · exact valid_of_validList witnessMasks_check
  · native_decide

def witnessMasks14 : List Nat :=
  [64, 65, 66, 68, 72, 80, 96, 192, 320, 576, 1088, 2112, 4160, 8256, 67, 69, 73, 81, 97, 193, 321, 1089, 2113, 4161, 8257, 70, 74, 82, 98, 194, 322, 578, 1090, 2114, 4162, 8258, 76, 84, 100, 196, 580, 1092, 2116, 4164, 8260, 88, 104, 200, 328, 584, 1096, 2120, 8264, 112, 336, 592, 2128, 4176, 8272, 224, 608, 1120, 2144, 4192, 8288, 448, 704, 1216, 2240, 4288, 8384, 832, 1344, 2368, 4416, 8512, 1600, 2624, 4672, 8768, 3136, 5184, 9280, 6208, 10304, 12352, 496, 480, 240, 1364, 1360, 340, 4681, 4680, 585]

def witness14 : Finset Nat := witnessMasks14.toFinset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower14 : ∃ F : Finset Nat, Valid 14 F ∧ F.card = 95 := by
  refine ⟨witness14, ?_, ?_⟩
  · exact valid_of_validList (L := witnessMasks14) (by native_decide)
  · native_decide

end Erdos272

#print axioms Erdos272.lower13
#print axioms Erdos272.lower14
