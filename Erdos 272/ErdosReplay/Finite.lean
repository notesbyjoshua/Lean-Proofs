import ErdosReplay.Checker

namespace ErdosReplay

def reflected (n s : Nat) : Nat :=
  (indices s).foldl (fun z i => add z (n-1-i)) 0

def coreList (n : Nat) : Array Nat :=
  (Array.range (1 <<< n)).filter (fun x => count x == 7 && ap x)

def reflectCore (n : Nat) (cs : Array Nat) (s : Nat) : Nat :=
  (indices s).foldl (fun z i => match findIndex cs (reflected n cs[i]!) with
    | some j => add z j | none => z) 0

def canonical (n : Nat) (cs : Array Nat) (s : Nat) : Nat :=
  min s (reflectCore n cs s)

-- Coverage is a check of actual header definitions, not a soundness theorem for replay.
def covers (n : Nat) (headers : Array CoreSpec) : Bool := Id.run do
  let cs := coreList n
  let hs := headers.filter (fun h => h.n == n)
  for m in [:1 <<< cs.size] do
    if count m < 4 then continue
    let c := canonical n cs m
    let direct := hs.any fun h => !h.isExact && h.memberPat == -1 && count h.mask == 4 &&
      (submask h.mask m || submask (reflectCore n cs h.mask) m)
    let exactHit := hs.any fun h => h.isExact && h.mask == c && h.memberPat == -1
    let split := (Array.range (1 <<< count c)).all fun p =>
      hs.any fun h => h.isExact && h.mask == c && h.memberPat == Int.ofNat p
    if !(direct || exactHit || split) then return false
  return true

def coversAnchors (n : Nat) (headers : Array AnchorSpec) : Bool := Id.run do
  for m in [:n] do
    for e in [2:n] do
      if 2*e <= m ∧ m+2*e < n then
        for d in [1:e] do
          if !headers.any (fun s => s.n == n && s.kind == 0 && s.m == m && s.d == d && s.e == e) then
            return false
  for a in [:n-8] do
    if !headers.any (fun s => s.n == n && s.kind == 1 && s.m == a && s.d == 0 && s.e == 0) then
      return false
  return true

def checkStar (n m : Nat) (classes : Array (Array Nat)) : Bool := Id.run do
  if m >= n ∨ classes.size > bound n m then return false
  let apb := apTable n
  let mut seen := 0
  for cls in classes do
    for i in [:cls.size] do
      let a := cls[i]!
      if decide (a >= (1 <<< n)) || !bit a m || bit seen a then return false
      for j in [:i] do
        if apb[a &&& cls[j]!]! then return false
      seen := add seen a
  let expected := (Array.range (1 <<< n)).filter fun x => bit x m
  return seen == pack expected

end ErdosReplay
