import Lean

/-! Executable port of the compact certificate replayers. The Python packer
    preserves the original C++ certificate format. `Optional.AnchorReplay`
    and `Optional.CoreContextQuotas` prove the soundness of accepted anchor
    and core certificates. -/
namespace ErdosReplay

abbrev Bits := Nat

def bit (s i : Nat) : Bool := (s &&& (1 <<< i)) != 0
def add (s i : Nat) : Nat := s ||| (1 <<< i)
def del (s i : Nat) : Nat := s ^^^ (s &&& (1 <<< i))
def diff (a b : Nat) : Nat := a ^^^ (a &&& b)
def full (n : Nat) : Nat := (1 <<< n) - 1
def firstBit (s : Nat) : Nat := Nat.log2 (s ^^^ (s-1))
def fastIndices (s : Nat) : Array Nat := Id.run do
  let mut r := #[]
  let mut x := s
  for _ in [:Nat.log2 s + 1] do
    if x == 0 then break
    let i := firstBit x
    r := r.push i
    x := x &&& (x-1)
  return r

def pack (xs : Array Nat) : Nat := xs.foldl add 0

def increasingTail (last : Nat) : List Nat → Bool
  | [] => true
  | next :: rest => decide (last < next) && increasingTail next rest

def increasingIndices : List Nat → Bool
  | [] => true
  | first :: rest => increasingTail first rest

def indices (s : Nat) : Array Nat :=
  let xs := fastIndices s
  if pack xs == s && increasingIndices xs.toList then xs
  else (Array.range (s.log2 + 1)).filter (s.testBit ·)

def count (s : Nat) : Nat := (indices s).size
def filterBits (xs : Array Nat) (p : Nat → Bool) : Nat :=
  (Array.range xs.size).foldl (fun r i => if p xs[i]! then add r i else r) 0

def submask (a b : Nat) : Bool := (a &&& b) == a

def ap (s : Nat) : Bool := Id.run do
  let xs := indices s
  if xs.isEmpty then return false
  if xs.size <= 2 then return true
  let d := xs[1]! - xs[0]!
  for i in [2:xs.size] do
    if xs[i]! - xs[i-1]! != d then return false
  return true

def apTable (n : Nat) : Array Bool := (Array.range (1 <<< n)).map ap

def seqMask (a d k : Nat) : Nat := pack ((Array.range k).map fun i => a+i*d)
def bound (n m : Nat) : Nat := 1+n*(n-1)/2+min m (n-1-m)/2
def target (n : Nat) : Nat := 5+n*(n-1)/2

def ensure (b : Bool) (msg : String) : Except String Unit :=
  if b then .ok () else .error msg

structure CoreSpec where
  n : Nat
  mask : Nat
  isExact : Bool
  memberPat : Int
  deriving Repr, DecidableEq

-- version 0 = base/v1; 1 = v2; 2 = dynamic; 3 = dynamic2; 4 = repair.
structure Context where
  version : Nat
  n : Nat
  p : Array Nat
  aps : Array Nat
  apb : Array Bool
  adj : Array Bits
  req : Array Bits
  qual : Array Bits
  capacity : Array Nat
  avoid : Array Bits
  nonAPThrough : Array Bits
  baseAP : Bits
  subAP : Array Bits
  through : Array Bits
  apPos : Array (Option Nat)
  dynReq : Array Bits
  deriving Inhabited

def graph (p : Array Nat) (apb : Array Bool) : Array Bits :=
  let vs := Array.range p.size
  vs.map fun i => filterBits vs fun j => i != j && apb[p[i]! &&& p[j]!]!

def findIndex (p : Array Nat) (d : Nat) : Option Nat :=
  p.findIdx? (· == d)

def samePool (given expected : Array Nat) : Bool :=
  given.size == expected.size && pack given == pack expected && count (pack given) == given.size

def coreAPs (n : Nat) : Array Nat :=
  let apb := apTable n
  (Array.range (1 <<< n)).filter fun x => apb[x]!

def coreList (n : Nat) : Array Nat :=
  (coreAPs n).filter fun x => count x == 7

def coreSelected (s : CoreSpec) : Array Nat :=
  let cs := coreList s.n
  (indices s.mask).map fun i => cs[i]!

def coreExcluded (s : CoreSpec) : Array Nat :=
  let cs := coreList s.n
  (indices (diff (full cs.size) s.mask)).map fun i => cs[i]!

def coreFree (s : CoreSpec) : Array Nat :=
  let cs := coreSelected s
  (coreAPs s.n).filter fun d => decide (count d <= 3) || cs.any (submask d)

def coreExpected (s : CoreSpec) : Array Nat :=
  let apb := apTable s.n
  let cs := coreSelected s
  let fs := coreExcluded s
  (Array.range (1 <<< s.n)).filter fun x =>
    decide (count x >= 2) && cs.all (fun c => (x &&& c) == 0 || apb[x &&& c]!) &&
    (!s.isExact || fs.all (fun c => !submask c x)) &&
    (decide (s.memberPat < 0) || (Array.range cs.size).all fun j =>
      if bit s.memberPat.toNat j then x == cs[j]! || apb[x &&& cs[j]!]! else x != cs[j]!)

inductive CoreRequest where
  | cover (d : Nat)
  | hitAP (d : Nat)
  | incompatible (d : Nat)
  | present (d : Nat)
  | disjoint (d : Nat)

def CoreRequest.test (apb : Array Bool) : CoreRequest → Nat → Bool
  | .cover d, x => submask d x
  | .hitAP d, x => x == d || (x &&& d) == 0
  | .incompatible d, x => !apb[x &&& d]!
  | .present d, x => x == d
  | .disjoint d, x => (x &&& d) == 0

def coreRequests (s : CoreSpec) : Array CoreRequest :=
  let cs := coreSelected s
  cs.map .cover ++ (coreFree s).map .hitAP ++
    (if s.isExact then (coreExcluded s).map .incompatible else #[]) ++
    (if s.memberPat >= 0 then (Array.range cs.size).map fun j =>
      if bit s.memberPat.toNat j then .present cs[j]! else .disjoint cs[j]! else #[])

def coreContext (version : Nat) (s : CoreSpec) (p : Array Nat) : Context :=
  let n := s.n
  let apb := apTable n
  let aps := coreAPs n
  let free := coreFree s
  let dyn := version == 2 || version == 3
  let through := if dyn then (Array.range n).map (fun m => filterBits aps fun x => bit x m) else #[]
  let subAP := if dyn then p.map (fun x => filterBits aps fun d => submask d x) else #[]
  let apPos := if dyn then aps.map (fun d => findIndex p d) else #[]
  let dynReq := if version == 3 then aps.map (fun d => filterBits p ((CoreRequest.hitAP d).test apb)) else #[]
  { version, n, p, aps, apb, adj := graph p apb, apPos, dynReq, subAP, through
    req := (coreRequests s).map (fun r => filterBits p (r.test apb))
    capacity := (Array.range n).map (fun m => bound n m - (free.filter fun d => bit d m).size)
    avoid := (Array.range n).map (fun m => filterBits p fun x => !bit x m)
    nonAPThrough := if dyn then (Array.range n).map (fun m => filterBits p fun x => !apb[x]! && bit x m) else #[]
    qual := (Array.range n).map (fun m => filterBits p fun x => !bit x m || free.contains x)
    baseAP := filterBits aps free.contains }

def checkCoreSetup (version : Nat) (s : CoreSpec) (p : Array Nat) : Bool :=
  let n := s.n
  let free := coreFree s
  decide (version <= 4) && (n == 13 || n == 14) &&
    decide (s.mask < (1 <<< (coreList n).size) ∧ count s.mask >= 4) &&
    decide (s.memberPat >= -1 ∧ s.memberPat < Int.ofNat (1 <<< (coreSelected s).size)) &&
    (decide (p.size <= 4096) && p.all (fun x => decide (x < (1 <<< n))) && samePool p (coreExpected s)) &&
    (Array.range n).all (fun m => decide ((free.filter fun d => bit d m).size <= bound n m))

def makeCore (version : Nat) (s : CoreSpec) (p : Array Nat) : Except String Context :=
  if checkCoreSetup version s p then .ok (coreContext version s p) else .error "invalid core context"

def greedy (adj : Array Bits) (v : Bits) : Array Bits := Id.run do
  let mut rem := v
  let mut cs := #[]
  for _ in [:adj.size] do
    if rem == 0 then break
    let mut avail := rem
    let mut c := 0
    for _ in [:adj.size] do
      if avail == 0 then break
      let i := firstBit avail
      c := add c i
      rem := del rem i
      avail := diff (del avail i) adj[i]!
    cs := cs.push c
  return cs

def repaired (adj : Array Bits) (left : Nat) (classes : Array Bits) : Array Bits := Id.run do
  let mut cs := classes
  if cs.size < left ∨ cs.size > left+15 then return cs
  for _ in [:2] do
    for j in (Array.range cs.size).reverse do
      if j < max 1 (left-1) then break
      let todo := cs[j]!
      if count todo > 5 then continue
      for v in indices todo do
        for i in [:j] do
          let z := cs[i]! &&& adj[v]!
          if z == 0 then
            cs := cs.set! i (add cs[i]! v)
            cs := cs.set! j (del cs[j]! v)
            break
          if count z != 1 then continue
          let u := firstBit z
          let mut found := false
          for k in [:j] do
            if k != i && (cs[k]! &&& adj[u]!) == 0 then
              cs := cs.set! k (add cs[k]! u)
              cs := cs.set! i (add (del cs[i]! u) v)
              cs := cs.set! j (del cs[j]! v)
              found := true
              break
          if found then break
    cs := cs.filter (· != 0)
    if cs.size < left then break
  return cs

def disjointColors : List Bits → Bits → Bool
  | [], _ => true
  | color :: colors, seen =>
    (seen &&& color) == 0 && disjointColors colors (seen ||| color)

def checkColors (adj : Array Bits) (v : Bits) (cs : Array Bits) : Bool :=
  (cs.foldl (· ||| ·) 0 == v) && disjointColors cs.toList 0 &&
    cs.all (fun color => (indices color).all (fun i => (color &&& adj[i]!) == 0))

structure State where
  v : Bits
  x : Bits
  h : Bits
  deriving Inhabited

structure Quotas where
  budget : Array Int
  qual : Array Bits
  covered : Bits
  deriving Inhabited

def quotas (c : Context) (s : State) : Quotas := Id.run do
  if c.version != 2 && c.version != 3 then
    return { budget := (Array.range c.n).map fun m =>
      Int.ofNat (c.capacity[m]!) - (count (diff s.h c.qual[m]!) : Int), qual := c.qual, covered := c.baseAP }
  let covered := (indices s.h).foldl (fun z i => z ||| c.subAP[i]!) c.baseAP
  let freev := (indices covered).foldl (fun z i => match c.apPos[i]! with
    | some j => add z j | none => z) 0
  let b := (Array.range c.n).map fun m =>
    (bound c.n m : Int) - (count (covered &&& c.through[m]!) : Int) -
      (count (s.h &&& c.nonAPThrough[m]!) : Int)
  return { budget := b, qual := c.avoid.map (fun a => a ||| freev), covered }

def coreSkip (s : State) (k : Nat) : State :=
  ⟨del s.v k, add s.x k, s.h⟩

def trimCoreQuota (s : State) (qual : Bits) : State :=
  ⟨s.v &&& qual, s.x ||| diff s.v qual, s.h⟩

def trimZeroCoreQuota (q : Quotas) (s : State) (m : Nat) : State :=
  if q.budget[m]! == 0 then trimCoreQuota s q.qual[m]! else s

def dynamicCoreCost (c : Context) (q : Quotas) (m i : Nat) : Nat :=
  count (diff (c.subAP[i]! &&& c.through[m]!) q.covered) +
    (if c.apb[c.p[i]!]! then 0 else 1)

def trimCoreCost (c : Context) (q : Quotas) (m : Nat) (s : State) (i : Nat) : State :=
  if i < c.p.size ∧ bit s.v i = true ∧ bit c.p[i]! m = true ∧
    (dynamicCoreCost c q m i : Int) > q.budget[m]!
  then coreSkip s i else s

def trimDynamicCoreQuota (c : Context) (q : Quotas) (s : State) (m : Nat) : State :=
  if q.budget[m]! ≤ 5 then
    (indices (diff s.v c.avoid[m]!)).foldl (trimCoreCost c q m) s
  else s

def prune (c : Context) (s : State) (q : Quotas) : State :=
  if c.version == 0 then s else
    let r := (Array.range c.n).foldl (trimZeroCoreQuota q) s
    if c.version == 2 || c.version == 3 then
      (Array.range c.n).foldl (trimDynamicCoreQuota c q) r
    else r

-- Each node is four ASCII bytes: tag and three base-64 digits encoding j+1.
def readNode (data : ByteArray) (pos : Nat) : Except String (Nat × Int) := do
  let off := 4*pos
  ensure (decide (off+4 <= data.size)) "truncated tree"
  let a := data[off+1]!.toNat
  let b := data[off+2]!.toNat
  let d := data[off+3]!.toNat
  ensure (decide (33 <= a ∧ a <= 96 ∧ 33 <= b ∧ b <= 96 ∧ 33 <= d ∧ d <= 96)) "bad node encoding"
  return (data[off]!.toNat, Int.ofNat (a-33 + 64*(b-33) + 4096*(d-33)) - 1)

def tag (c : Char) : Nat := c.toNat

def qHit (cls : Array Bits) (qual : Bits) (need : Nat) : Except String Bits := do
  let mut es := (Array.range cls.size).filter fun i => (cls[i]! &&& qual) != 0
  ensure (decide (need > 0 ∧ need <= es.size)) "quota hitting set"
  let r := es.size-need+1
  let mut hit := 0
  for _ in [:r] do
    let mut best := es[0]!
    for i in es do
      let a := count (cls[i]! &&& qual)
      let b := count (cls[best]! &&& qual)
      if a < b ∨ (a = b ∧ i < best) then best := i
    hit := hit ||| (cls[best]! &&& qual)
    es := es.filter (· != best)
  return hit

def coreChildren (cls : Array Bits) (hit left : Nat) (standard : Bool) : List Nat :=
  (((Array.range cls.size).reverse.toList).filter fun i =>
    !standard || decide (left ≤ i+1)).flatMap fun i => (indices (cls[i]! &&& hit)).toList

def coreChild (c : Context) (s : State) (k : Nat) : State :=
  ⟨s.v &&& c.adj[k]!, s.x &&& c.adj[k]!, add s.h k⟩

def walkCoreChildren (c : Context) (visit : State → Nat → Except String Nat) :
    List Nat → State → Nat → Except String Nat
  | [], _, pos => .ok pos
  | k :: ks, s, pos => do
    ensure (bit s.v k) "child absent"
    let next ← visit (coreChild c s k) pos
    walkCoreChildren c visit ks (coreSkip s k) next

inductive CoreDecision where
  | closed
  | branch (s : State) (children : List Nat)

inductive CoreTag where
  | capacity | size | requirement | pivot | dynamic | weighted | color | quota
  | branchRequirement | branchPivot | branchQuota | branchDynamic | branchStandard
  deriving DecidableEq

def coreTag : Nat → Except String CoreTag
  | 75 => .ok .capacity
  | 83 => .ok .size
  | 82 => .ok .requirement
  | 80 => .ok .pivot
  | 68 => .ok .dynamic
  | 87 => .ok .weighted
  | 67 => .ok .color
  | 81 => .ok .quota
  | 114 => .ok .branchRequirement
  | 112 => .ok .branchPivot
  | 113 => .ok .branchQuota
  | 100 => .ok .branchDynamic
  | 66 => .ok .branchStandard
  | _ => .error "unknown core tag"

def coreColors (c : Context) (left v : Nat) : Array Bits :=
  let cls := greedy c.adj v
  if c.version == 4 then repaired c.adj left cls else cls

def coreNeed (left : Nat) (q : Quotas) (m : Nat) : Nat :=
  ((left : Int) - q.budget[m]!).toNat

def coreStepAfterPrune (c : Context) (s : State) (q : Quotas) (t : CoreTag) (jj : Int)
    (left : Nat) : Except String CoreDecision := do
  let j := jj.toNat
  let goodIdx := fun (k : Nat) => decide (jj >= 0 ∧ j < k)
  let colors := fun () => coreColors c left s.v
  let branch := fun cls hit standard => CoreDecision.branch s (coreChildren cls hit left standard)
  match t with
  | .capacity => throw "misplaced capacity leaf"
  | .size =>
    ensure (decide (count s.v < left)) "size leaf"
    return .closed
  | .requirement =>
    ensure (goodIdx c.req.size && (c.req[j]! &&& (s.h ||| s.v)) == 0) "requirement leaf"
    return .closed
  | .pivot =>
    ensure (goodIdx c.p.size && bit (s.v ||| s.x) j && diff s.v c.adj[j]! == 0) "pivot leaf"
    return .closed
  | .dynamic =>
    ensure (c.version == 3 && goodIdx c.aps.size && bit q.covered j &&
      (c.dynReq[j]! &&& (s.h ||| s.v)) == 0) "dynamic leaf"
    return .closed
  | .weighted =>
    ensure (c.version != 0 && goodIdx (1 <<< c.n) && decide (j > 0)) "weighted mask"
    let rem := (indices j).foldl (fun z m => z &&& q.qual[m]!) s.v
    let cap := (indices j).foldl (fun z m => z + q.budget[m]!) 0
    let cls := greedy c.adj rem
    ensure (checkColors c.adj rem cls && decide ((cls.size : Int) + cap < (left : Int))) "weighted leaf"
    return .closed
  | .color =>
    let cls := colors ()
    ensure (checkColors c.adj s.v cls && decide (cls.size < left)) "color leaf"
    return .closed
  | .quota =>
    let cls := colors ()
    ensure (checkColors c.adj s.v cls && goodIdx c.n &&
      decide ((cls.filter fun z => (z &&& q.qual[j]!) != 0).size < coreNeed left q j)) "quota leaf"
    return .closed
  | .branchRequirement =>
    let cls := colors ()
    let hit := s.v &&& c.req[j]!
    ensure (checkColors c.adj s.v cls && goodIdx c.req.size &&
      (s.h &&& c.req[j]!) == 0 && hit != 0) "requirement branch"
    return branch cls hit false
  | .branchPivot =>
    let cls := colors ()
    let hit := diff s.v c.adj[j]!
    ensure (checkColors c.adj s.v cls && goodIdx c.p.size && bit (s.v ||| s.x) j && hit != 0) "pivot branch"
    return branch cls hit false
  | .branchQuota =>
    let cls := colors ()
    ensure (checkColors c.adj s.v cls && goodIdx c.n) "quota branch index"
    let hit ← qHit cls q.qual[j]! (coreNeed left q j)
    let unhit := diff q.qual[j]! hit
    ensure (decide ((cls.filter fun b => (b &&& unhit) != 0).size < coreNeed left q j) &&
      decide (hit < 2^c.p.size) && hit != 0) "incomplete quota hit"
    return branch cls hit false
  | .branchDynamic =>
    let cls := colors ()
    let hit := s.v &&& c.dynReq[j]!
    ensure (checkColors c.adj s.v cls && c.version == 3 && goodIdx c.aps.size && bit q.covered j &&
      (s.h &&& c.dynReq[j]!) == 0 && hit != 0) "dynamic branch"
    return branch cls hit false
  | .branchStandard =>
    let cls := colors ()
    ensure (checkColors c.adj s.v cls) "bad coloring"
    return branch cls s.v true

def coreStep (c : Context) (data : ByteArray) (s : State) (pos : Nat) : Except String CoreDecision := do
  let (t, jj) ← readNode data pos
  let rule ← coreTag t
  let left := target c.n - count s.h
  ensure (decide (left > 0 ∧ s.h < 2^c.p.size)) "invalid selected state"
  let q := quotas c s
  if rule = .capacity then
    let j := jj.toNat
    ensure (c.version != 0 && decide (jj >= 0 ∧ j < c.n ∧ q.budget[j]! < 0)) "capacity leaf"
    return .closed
  if c.version != 0 then ensure (q.budget.all (fun z => decide (z >= 0))) "unclosed capacity"
  let r := prune c s q
  ensure (decide (r.v < 2^c.p.size)) "invalid residual state"
  coreStepAfterPrune c r q rule jj left

-- Structural recursion on depth; all original search trees have depth < target.
def replayCore (c : Context) (data : ByteArray) : Nat → State → Nat → Except String Nat
  | 0, _, _ => .error "depth exceeded"
  | fuel+1, s, pos => do
    match ← coreStep c data s pos with
    | .closed => return pos+1
    | .branch r children => walkCoreChildren c (replayCore c data fuel) children r (pos+1)

def runCore (version : Nat) (s : CoreSpec) (p : Array Nat) (tree : String) : Except String Nat := do
  let c ← makeCore version s p
  let data := tree.toUTF8
  let k ← replayCore c data (target s.n + 1) {v := full p.size, x := 0, h := 0} 0
  ensure (4*k == data.size) "trailing nodes"
  return k

structure AnchorSpec where
  n : Nat
  kind : Nat
  m : Nat
  d : Nat
  e : Nat
  deriving Repr, DecidableEq

def anchors (s : AnchorSpec) : Except String (Array Nat) := do
  if s.kind == 0 then
    ensure (decide (0 < s.d ∧ s.d < s.e ∧ 2*s.e <= s.m ∧ s.m+2*s.e < s.n)) "exceptional header"
    return #[seqMask (s.m-2*s.d) s.d 5, add (1 <<< s.m) (s.m-2*s.d), add (1 <<< s.m) (s.m+2*s.d),
             seqMask (s.m-2*s.e) s.e 5, add (1 <<< s.m) (s.m-2*s.e), add (1 <<< s.m) (s.m+2*s.e)]
  ensure (s.kind == 1 && decide (s.m+8 < s.n) && s.d == 0 && s.e == 0) "nine header"
  let a := s.m
  return #[seqMask a 1 9, seqMask a 2 5, seqMask a 1 8, seqMask (a+1) 1 8,
           seqMask (a+1) 1 7, seqMask a 2 4, seqMask (a+2) 2 4, seqMask (a+2) 2 3]

def replayAnchor (n base : Nat) (p adj avoid : Array Bits) (data : ByteArray) :
    Nat → Bits → Nat → Nat → Nat → Except String Nat
  | 0, _, _, _, _ => .error "anchor depth"
  | fuel+1, v, h, common, pos => do
    let (t,jj) ← readNode data pos
    let j := jj.toNat
    let left := target n-base-h
    ensure (decide (left > 0)) "anchor target reached"
    if t == tag 'S' then
      ensure (decide (count v < left)) "anchor size"
      return pos+1
    if t == tag 'A' then
      ensure (decide (jj >= 0 ∧ j < n) && bit common j && (v &&& avoid[j]!) == 0) "anchor avoid leaf"
      return pos+1
    let cls := greedy adj v
    ensure (checkColors adj v cls) "anchor coloring"
    if t == tag 'C' then
      ensure (decide (cls.size < left)) "anchor color bound"
      return pos+1
    let hit ← if t == tag 'a' then do
        ensure (decide (jj >= 0 ∧ j < n) && bit common j && (v &&& avoid[j]!) != 0) "anchor avoid branch"
        pure (v &&& avoid[j]!)
      else if t == tag 'B' then pure v else throw "unknown anchor tag"
    let mut v := v
    let mut pos := pos+1
    for i in (Array.range cls.size).reverse do
      if t == tag 'B' && decide (i+1 < left) then break
      for k in indices (cls[i]! &&& hit) do
        ensure (bit v k) "anchor child absent"
        pos ← replayAnchor n base p adj avoid data fuel (v &&& adj[k]!) (h+1) (common &&& p[k]!) pos
        v := del v k
    return pos

def runAnchor (s : AnchorSpec) (p : Array Nat) (tree : String) : Except String Nat := do
  ensure (s.n == 13 || s.n == 14) "anchor ground set"
  let a ← anchors s
  let apb := apTable s.n
  ensure (count (pack a) == a.size && a.all (fun x => a.all fun y => x == y || apb[x &&& y]!)) "anchor compatibility"
  let expected := (Array.range (1 <<< s.n)).filter fun x => decide (count x >= 2) && !a.contains x && a.all (fun y => apb[x &&& y]!)
  ensure (p.all (fun x => decide (x < (1 <<< s.n))) && samePool p expected) "anchor pool"
  let data := tree.toUTF8
  let avoid := (Array.range s.n).map fun m => filterBits p fun x => !bit x m
  let k ← replayAnchor s.n a.size p (graph p apb) avoid data (target s.n+1) (full p.size) 0 (a.foldl (·&&&·) (full s.n)) 0
  ensure (4*k == data.size) "anchor trailing nodes"
  return k

def acceptsCore (version : Nat) (s : CoreSpec) (p : Array Nat) (tree : String) (nodes : Nat) : Bool :=
  match runCore version s p tree with
  | .ok k => k == nodes
  | .error _ => false

def acceptsAnchor (s : AnchorSpec) (p : Array Nat) (tree : String) (nodes : Nat) : Bool :=
  match runAnchor s p tree with
  | .ok k => k == nodes
  | .error _ => false

end ErdosReplay
