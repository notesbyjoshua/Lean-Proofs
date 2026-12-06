import ErdosReplay.Exact
import Optional.SetStatement

namespace Erdos272

theorem exactValue_iff_setExactValue {n B : Nat} (hB : 1 < B) :
    ExactValue n B ↔ SetExactValue n B :=
  setExactValueNonempty_iff_masks.symm.trans (setExactValue_iff_nonempty hB).symm

theorem setExact13 : SetExactValue 13 82 :=
  (exactValue_iff_setExactValue (by decide)).mp exact13

theorem setExact14 : SetExactValue 14 95 :=
  (exactValue_iff_setExactValue (by decide)).mp exact14

theorem setExact13_nonempty : SetExactValueNonempty 13 82 :=
  (setExactValue_iff_nonempty (by decide)).mp setExact13

theorem setExact14_nonempty : SetExactValueNonempty 14 95 :=
  (setExactValue_iff_nonempty (by decide)).mp setExact14

end Erdos272

#print axioms Erdos272.exactValue_iff_setExactValue
#print axioms Erdos272.setExact13
#print axioms Erdos272.setExact14
#print axioms Erdos272.setExact13_nonempty
#print axioms Erdos272.setExact14_nonempty
