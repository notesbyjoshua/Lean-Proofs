import Optional.RankReduction

namespace Erdos272

def exc13_0 : List Nat := [124, 341, 20, 80, 17, 272]

def exc13_1 : List Nat := [248, 682, 40, 160, 34, 544]

def exc13_2 : List Nat := [496, 1364, 80, 320, 68, 1088]

def exc13_3 : List Nat := [496, 4681, 80, 320, 65, 4160]

def exc13_4 : List Nat := [1364, 4681, 68, 1088, 65, 4160]

def exc13_5 : List Nat := [992, 2728, 160, 640, 136, 2176]

def exc13_6 : List Nat := [1984, 5456, 320, 1280, 272, 4352]

def exceptionalMasks13 : List (List Nat) := [exc13_0, exc13_1, exc13_2, exc13_3, exc13_4, exc13_5, exc13_6]

def Exceptional13 (F : Finset Nat) : Prop :=
  ∃ E ∈ exceptionalMasks13, E.toFinset ⊆ F

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankSupport13_checked : rankSupportScan 13 exceptionalMasks13 = true := by
  native_decide

theorem rankReduction13 (F : Finset Nat) (hv : Valid 13 F) (hm : MaximalValid 13 F)
    (hs : ¬ Starred 13 F) (hbig : 82 < F.card) :
    Exceptional13 F ∨ ForcedNine 13 F ∨ Four 13 F :=
  rankReduction_of_scan (Or.inl rfl) rankSupport13_checked hv hm hs hbig

def exc14_0 : List Nat := [124, 341, 20, 80, 17, 272]

def exc14_1 : List Nat := [248, 682, 40, 160, 34, 544]

def exc14_2 : List Nat := [496, 1364, 80, 320, 68, 1088]

def exc14_3 : List Nat := [496, 4681, 80, 320, 65, 4160]

def exc14_4 : List Nat := [1364, 4681, 68, 1088, 65, 4160]

def exc14_5 : List Nat := [992, 2728, 160, 640, 136, 2176]

def exc14_6 : List Nat := [992, 9362, 160, 640, 130, 8320]

def exc14_7 : List Nat := [2728, 9362, 136, 2176, 130, 8320]

def exc14_8 : List Nat := [1984, 5456, 320, 1280, 272, 4352]

def exc14_9 : List Nat := [3968, 10912, 640, 2560, 544, 8704]

def exceptionalMasks14 : List (List Nat) := [exc14_0, exc14_1, exc14_2, exc14_3, exc14_4, exc14_5, exc14_6, exc14_7, exc14_8, exc14_9]

def Exceptional14 (F : Finset Nat) : Prop :=
  ∃ E ∈ exceptionalMasks14, E.toFinset ⊆ F

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankSupport14_checked : rankSupportScan 14 exceptionalMasks14 = true := by
  native_decide

theorem rankReduction14 (F : Finset Nat) (hv : Valid 14 F) (hm : MaximalValid 14 F)
    (hs : ¬ Starred 14 F) (hbig : 95 < F.card) :
    Exceptional14 F ∨ ForcedNine 14 F ∨ Four 14 F :=
  rankReduction_of_scan (Or.inr rfl) rankSupport14_checked hv hm hs hbig

end Erdos272

#print axioms Erdos272.rankReduction13
#print axioms Erdos272.rankReduction14
