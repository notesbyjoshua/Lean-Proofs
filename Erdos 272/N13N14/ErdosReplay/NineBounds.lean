import Mathlib.Tactic.FinCases
import Optional.AnchorReplay
import Optional.StarBridge
import ErdosReplay.Cases.Case0820
import ErdosReplay.Cases.Case0821
import ErdosReplay.Cases.Case0822
import ErdosReplay.Cases.Case0823
import ErdosReplay.Cases.Case0824
import ErdosReplay.Cases.Case0716
import ErdosReplay.Cases.Case0717
import ErdosReplay.Cases.Case0718
import ErdosReplay.Cases.Case0719
import ErdosReplay.Cases.Case0720
import ErdosReplay.Cases.Case0721

namespace ErdosReplay
open Erdos272

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem verifiedNineCase {s : AnchorSpec} {p : Array Nat} {tree : String}
    {a : Nat} (header : anchors s = .ok (nineAnchors a).toArray)
    (checked : verifyPackedAnchor s p tree = true)
    (F : Finset Nat) (hv : Valid s.n F) (hn : ¬ Starred s.n F)
    (hm : MinTwo s.n F) (ha : (nineAnchors a).toFinset ⊆ F) :
    F.card < target s.n :=
  verifyPackedAnchor_sound header checked F hv hn hm (by simpa using ha)

private theorem nine13_at (i : Fin 5) (F : Finset Nat) (hv : Valid 13 F)
    (hn : ¬ Starred 13 F) (ha : (nineAnchors i.val).toFinset ⊆ F) :
    F.card < 83 := by
  have hm := minTwo_of_nonstar F hv hn smallIsSingleton13 singletonForces13
  fin_cases i
  · exact verifiedNineCase (s := Case0820.spec) (a := 0) (p := Case0820.pool) (tree := Case0820.tree) rfl
      (by native_decide) F hv hn hm ha
  · exact verifiedNineCase (s := Case0821.spec) (a := 1) (p := Case0821.pool) (tree := Case0821.tree) rfl
      (by native_decide) F hv hn hm ha
  · exact verifiedNineCase (s := Case0822.spec) (a := 2) (p := Case0822.pool) (tree := Case0822.tree) rfl
      (by native_decide) F hv hn hm ha
  · exact verifiedNineCase (s := Case0823.spec) (a := 3) (p := Case0823.pool) (tree := Case0823.tree) rfl
      (by native_decide) F hv hn hm ha
  · exact verifiedNineCase (s := Case0824.spec) (a := 4) (p := Case0824.pool) (tree := Case0824.tree) rfl
      (by native_decide) F hv hn hm ha

theorem nine13_bound (F : Finset Nat) (hv : Valid 13 F) (h : ForcedNine 13 F) :
    F.card ≤ 82 := by
  by_cases hs : Starred 13 F
  · exact StarBridge.star13_bound F hv hs
  obtain ⟨a, hstart, ha⟩ := h
  have hb := nine13_at ⟨a, by omega⟩ F hv hs ha
  omega

private theorem nine14_at (i : Fin 6) (F : Finset Nat) (hv : Valid 14 F)
    (hn : ¬ Starred 14 F) (ha : (nineAnchors i.val).toFinset ⊆ F) :
    F.card < 96 := by
  have hm := minTwo_of_nonstar F hv hn smallIsSingleton14 singletonForces14
  fin_cases i
  · exact verifiedNineCase (s := Case0716.spec) (a := 0) (p := Case0716.pool) (tree := Case0716.tree) rfl
      (by native_decide) F hv hn hm ha
  · exact verifiedNineCase (s := Case0717.spec) (a := 1) (p := Case0717.pool) (tree := Case0717.tree) rfl
      (by native_decide) F hv hn hm ha
  · exact verifiedNineCase (s := Case0718.spec) (a := 2) (p := Case0718.pool) (tree := Case0718.tree) rfl
      (by native_decide) F hv hn hm ha
  · exact verifiedNineCase (s := Case0719.spec) (a := 3) (p := Case0719.pool) (tree := Case0719.tree) rfl
      (by native_decide) F hv hn hm ha
  · exact verifiedNineCase (s := Case0720.spec) (a := 4) (p := Case0720.pool) (tree := Case0720.tree) rfl
      (by native_decide) F hv hn hm ha
  · exact verifiedNineCase (s := Case0721.spec) (a := 5) (p := Case0721.pool) (tree := Case0721.tree) rfl
      (by native_decide) F hv hn hm ha

theorem nine14_bound (F : Finset Nat) (hv : Valid 14 F) (h : ForcedNine 14 F) :
    F.card ≤ 95 := by
  by_cases hs : Starred 14 F
  · exact StarBridge.star14_bound F hv hs
  obtain ⟨a, hstart, ha⟩ := h
  have hb := nine14_at ⟨a, by omega⟩ F hv hs ha
  omega

end ErdosReplay

#print axioms ErdosReplay.nine13_bound
#print axioms ErdosReplay.nine14_bound
