import ErdosReplay.Finite
import Optional.CoreRules

namespace Erdos272.N15

abbrev coreIndex15 := ErdosReplay.coreList 15

def canonicalCore15 (mask : Nat) : Nat := ErdosReplay.canonical 15 coreIndex15 mask

def coreRepresentatives15 : List Nat :=
  (List.range 4096).filter fun mask =>
    decide (4 ≤ ErdosReplay.count mask) && (canonicalCore15 mask == mask)

theorem coreIndex15_order : coreIndex15 =
    #[127, 254, 508, 1016, 2032, 4064, 5461, 8128, 10922, 16256, 21844, 32512] := by
  native_decide

theorem coreIndex15_ap : coreIndex15.toList.toFinset = (apMasks 15 7).toFinset := by
  native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coreRepresentatives15_count : coreRepresentatives15.length = 1953 := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coreRepresentatives15_exhaustive :
    ∀ mask : Fin 4096, 4 ≤ ErdosReplay.count mask.val → canonicalCore15 mask.val ∈ coreRepresentatives15 := by
  native_decide

end Erdos272.N15

#print axioms Erdos272.N15.coreRepresentatives15_count
#print axioms Erdos272.N15.coreRepresentatives15_exhaustive
