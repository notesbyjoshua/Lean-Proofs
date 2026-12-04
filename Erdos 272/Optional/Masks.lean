import Lean

namespace Erdos272

/-- Mask of k consecutive terms with zero-based start a and positive step d. -/
def apMask (a d k : Nat) : Nat :=
  ((List.range k).map fun i => 2 ^ (a + i * d)).sum

/-- All k-term AP masks in [n], without duplicates. -/
def apMasks (n k : Nat) : List Nat :=
  ((List.range n).flatMap fun a =>
    (List.range n).filterMap fun j =>
      let d := j + 1
      if 0 < k ∧ a + (k - 1) * d < n then
        some (apMask a d k)
      else none).eraseDups

def allAPs (n : Nat) : List Nat :=
  (List.range n).flatMap fun j => apMasks n (j + 1)

def isAP (n s : Nat) : Bool := (allAPs n).contains s

def contained (t s : Nat) : Bool := (t &&& s) == t

def setSize (n s : Nat) : Nat :=
  ((List.range n).filter fun i => contained (2 ^ i) s).length

def apLookup (n : Nat) : Array Bool :=
  let aps := allAPs n
  ((List.range (2^n)).map fun a => aps.contains a).toArray

theorem lookup_eq {n x : Nat} (hx : x < 2^n) :
    (apLookup n)[x]?.getD false = isAP n x := by
  simp [apLookup, List.getElem?_toArray, List.getElem?_map, List.getElem?_range, hx, isAP]

def apFromTable (n : Nat) (table : Array Bool) (x : Nat) : Bool :=
  match table[x]? with
  | some y => y
  | none => isAP n x

theorem apFromTable_eq (n x : Nat) : apFromTable n (apLookup n) x = isAP n x := by
  by_cases hx : x < 2^n
  · simp [apFromTable, apLookup, List.getElem?_toArray, List.getElem?_map, List.getElem?_range, hx, isAP]
  · have hlen : (List.range (2^n)).length ≤ x := by simpa using Nat.le_of_not_gt hx
    simp [apFromTable, apLookup, List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_none hlen]

end Erdos272
