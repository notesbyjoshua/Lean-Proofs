import Optional.Masks

namespace ErdosReplay.StarBridge
open Erdos272

abbrev Partition := List (List Nat)

private def partitions (source : String) : Array Partition :=
  ((Lean.Json.parse source >>= Lean.fromJson?).toOption).getD #[]

def partitions13 := partitions (include_str "../N13N14/Star/star13.json")
def partitions14 := partitions (include_str "../N13N14/Star/star14.json")

def partitionOK (n m : Nat) (C : Partition) : Bool :=
  let table := apLookup n
  C.length ≤ 1+n*(n-1)/2+(min m (n-1-m))/2 &&
    C.flatten.mergeSort == (List.range (2^n)).filter (contained (2^m)) &&
    C.all fun cls => cls.all fun a => cls.all fun b =>
      a == b || !(table[a &&& b]?.getD false)

theorem partitions13_ok : ∀ m : Fin 13, partitionOK 13 m partitions13[m.val]! = true := by
  native_decide

theorem partitions14_ok : ∀ m : Fin 14, partitionOK 14 m partitions14[m.val]! = true := by
  native_decide

end ErdosReplay.StarBridge
