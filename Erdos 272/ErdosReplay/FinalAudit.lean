import ErdosReplay.SetExact
import Optional.FormalConjecturesBridge

namespace Erdos272

example : ExactValue 13 82 := exact13
example : ExactValue 14 95 := exact14
example : SetExactValue 13 82 := setExact13
example : SetExactValue 14 95 := setExact14
example : SetExactValueNonempty 13 82 := setExact13_nonempty
example : SetExactValueNonempty 14 95 := setExact14_nonempty

theorem formalConjectures_exact13 : maxArithInterCard 13 = 82 :=
  setExact13.maxArithInterCard_eq

theorem formalConjectures_exact14 : maxArithInterCard 14 = 95 :=
  setExact14.maxArithInterCard_eq

end Erdos272

#print axioms Erdos272.exact13
#print axioms Erdos272.exact14
#print axioms Erdos272.setExact13
#print axioms Erdos272.setExact14
#print axioms Erdos272.setExact13_nonempty
#print axioms Erdos272.setExact14_nonempty
#print axioms Erdos272.SetExactValue.maxArithInterCard_eq
#print axioms Erdos272.formalConjectures_exact13
#print axioms Erdos272.formalConjectures_exact14
