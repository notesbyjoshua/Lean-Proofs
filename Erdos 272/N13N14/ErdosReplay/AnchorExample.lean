import Optional.AnchorReplay
import ErdosReplay.Cases.Case0813

namespace ErdosReplay
open Erdos272

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptional13_center4_bound (F : Finset Nat) (hv : Valid 13 F) (hn : ¬ Starred 13 F)
    (ha : [124, 341, 20, 80, 17, 272].toFinset ⊆ F) : F.card ≤ 82 := by
  let a : Array Nat := #[124, 20, 80, 341, 17, 272]
  have hs : anchors Case0813.spec = .ok a := rfl
  have hc : verifyPackedAnchor Case0813.spec Case0813.pool Case0813.tree = true := by native_decide
  have hm := minTwo_of_nonstar F hv hn smallIsSingleton13 singletonForces13
  have he : a.toList.toFinset = [124, 341, 20, 80, 17, 272].toFinset := by native_decide
  have h := verifyPackedAnchor_sound hs hc F hv hn hm (he.symm ▸ ha)
  change F.card < 83 at h
  omega

end ErdosReplay

#print axioms ErdosReplay.exceptional13_center4_bound
#print axioms ErdosReplay.verifyPackedAnchor_sound
