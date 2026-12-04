import Optional.AnchorRules
import ErdosReplay.Checker

namespace ErdosReplay
open Erdos272

private def classMasks (p : Array Nat) (cls : Array Bits) : List (List Nat) :=
  cls.toList.map fun bits => (indices bits).toList.map fun i => p[i]!

private def decodeAnchorTree (n base : Nat) (p adj avoid : Array Bits)
    (data : ByteArray) : Nat → Bits → Nat → Nat → Except String (AnchorCertificate × Nat)
  | 0, _, _, _ => .error "anchor depth"
  | fuel+1, pool, h, pos => do
    let (t, j) ← readNode data pos
    if t == tag 'S' then return (.size, pos+1)
    if t == tag 'A' then return (.common j.toNat, pos+1)
    let cls := greedy adj pool
    if t == tag 'C' then return (.color (classMasks p cls), pos+1)
    let hit ← if t == tag 'a' then pure (pool &&& avoid[j.toNat]!)
      else if t == tag 'B' then pure pool else throw "unknown anchor tag"
    let left := target n-base-h
    let mut v := pool
    let mut next := pos+1
    let mut branches := #[]
    for i in (Array.range cls.size).reverse do
      if t == tag 'B' && decide (i+1 < left) then break
      for k in indices (cls[i]! &&& hit) do
        let (child, stop) ← decodeAnchorTree n base p adj avoid data fuel (v &&& adj[k]!) (h+1) next
        branches := branches.push (p[k]!, child)
        next := stop
        v := del v k
    let tail := if t == tag 'a' then .common j.toNat
      else .color (classMasks p (cls.extract 0 (left-1)))
    return (branches.toList.foldr (fun (x, yes) no => .split x yes no) tail, next)

def verifyPackedAnchor (s : AnchorSpec) (p : Array Nat) (tree : String) : Bool :=
  match anchors s with
  | .error _ => false
  | .ok a =>
    let apb := apTable s.n
    let table := apLookup s.n
    let avoid := (Array.range s.n).map fun m => filterBits p fun x => !bit x m
    let data := tree.toUTF8
    match decodeAnchorTree s.n a.size p (graph p apb) avoid data (target s.n+1) (full p.size) 0 0 with
    | .error _ => false
    | .ok (cert, stop) =>
      decide (4*stop = data.size) &&
        checkAnchorCertificate s.n (target s.n) (apFromTable s.n table) cert a.toList.toFinset
          (candidatePool s.n a.toList \ a.toList.toFinset)

theorem verifyPackedAnchor_sound {s : AnchorSpec} {p a : Array Nat} {tree : String}
    (ha : anchors s = .ok a) (hc : verifyPackedAnchor s p tree = true)
    (F : Finset Nat) (hv : Valid s.n F) (hn : ¬ Starred s.n F)
    (hm : MinTwo s.n F) (hf : a.toList.toFinset ⊆ F) :
    F.card < target s.n := by
  simp only [verifyPackedAnchor, ha] at hc
  split at hc
  · contradiction
  · rename_i cert stop he
    simp only [Bool.and_eq_true] at hc
    have hcf := hc.2
    refine checkAnchorCertificate_sound cert (apFromTable_eq s.n) hcf hv hn hf ?_
    intro x hx
    obtain ⟨hxF, hxA⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨family_subset_candidatePool F hv hm a.toList hf hxF, hxA⟩

end ErdosReplay
