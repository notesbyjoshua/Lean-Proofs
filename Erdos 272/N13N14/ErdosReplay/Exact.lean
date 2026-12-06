import «Erdos272N=13and14»
import ErdosReplay.CoreBounds

namespace Erdos272

theorem exact13 : ExactValue 13 82 :=
  exact13_of_four (fun _ hv hm hs hf => ErdosReplay.archivedFourBound (Or.inl rfl) hv hm hs hf)

theorem exact14 : ExactValue 14 95 :=
  exact14_of_four (fun _ hv hm hs hf => ErdosReplay.archivedFourBound (Or.inr rfl) hv hm hs hf)

end Erdos272

#print axioms Erdos272.exact13
#print axioms Erdos272.exact14
