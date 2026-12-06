import N15.RankCapacity

namespace Erdos272.N15

private def digit (byte : UInt8) : Option Nat :=
  let b := byte.toNat
  if 65 ≤ b && b ≤ 90 then some (b-65)
  else if 97 ≤ b && b ≤ 122 then some (b-71)
  else if 48 ≤ b && b ≤ 57 then some (b+4)
  else if b == 43 then some 62
  else if b == 47 then some 63
  else none

private def token (data : ByteArray) (pos : Nat) : Option (Nat × Nat) := do
  let a ← data[pos]? >>= digit
  let b ← data[pos+1]? >>= digit
  let c ← data[pos+2]? >>= digit
  return (a*4096 + b*64 + c, pos+3)

private def takeMany (read : Nat → Option (α × Nat)) :
    Nat → Nat → List α → Option (List α × Nat)
  | 0, pos, acc => some (acc.reverse, pos)
  | k+1, pos, acc => do
    let (a, pos) ← read pos
    takeMany read k pos (a :: acc)

private def colorClass (data : ByteArray) (pos : Nat) : Option (List Nat × Nat) := do
  let (len, pos) ← token data pos
  takeMany (token data) len pos []

private def cover (data : ByteArray) : Nat → Nat → Option (RankCover × Nat)
  | 0, _ => none
  | fuel+1, pos => do
    let (tag, pos) ← token data pos
    if tag == 0 then
      let (len, pos) ← token data pos
      let (classes, pos) ← takeMany (colorClass data) len pos []
      return (.color classes, pos)
    else if tag == 1 then
      let (a, pos) ← token data pos
      let (yes, pos) ← cover data fuel pos
      let (no, pos) ← cover data fuel pos
      return (.split a yes no, pos)
    else none

private def onAvoider (data : ByteArray) (pos : Nat) : Option ((Nat × RankCover) × Nat) := do
  let (a, pos) ← token data pos
  let (tree, pos) ← cover data 64 pos
  return ((a, tree), pos)

private def capacity (data : ByteArray) : Option RankCapacity := do
  let (tag, pos) ← token data 0
  let (result, pos) ←
    if tag == 0 then
      let (tree, pos) ← cover data 64 pos
      pure (RankCapacity.direct tree, pos)
    else if tag == 1 then
      let (point, pos) ← token data pos
      let (num, pos) ← token data pos
      let (cases, pos) ← takeMany (onAvoider data) num pos []
      pure (RankCapacity.avoid point cases, pos)
    else none
  if pos == data.size then some result else none

def checkPackedRankCapacity (A : List Nat) (payload : String) : Bool :=
  match capacity payload.toUTF8 with
  | none => false
  | some cert => checkRankCapacity (apFromTable 15 (apLookup 15)) A cert

theorem checkPackedRankCapacity_sound {F : Finset Nat} {A : List Nat} {payload : String}
    (hc : checkPackedRankCapacity A payload = true) (hv : Valid 15 F)
    (hstar : ¬ Starred 15 F) (hA : A.toFinset ⊆ F) : F.card < 110 := by
  unfold checkPackedRankCapacity at hc
  split at hc
  · contradiction
  · exact checkRankCapacity_sound hv hstar hA _ hc

end Erdos272.N15

#print axioms Erdos272.N15.checkPackedRankCapacity_sound
