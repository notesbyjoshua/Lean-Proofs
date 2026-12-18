import Nonstarred.Cutoff820.ShortCore820.ArithmeticCertificateSyntax

namespace Erdos272.Nonstarred.Cutoff820.WindowArithmetic

open WindowCertificate

core_rooted_certificate rooted1042 1042 1042
core_rooted_certificate rooted1043 1043 1043
core_rooted_certificate rooted1044 1044 1044
core_rooted_certificate rooted1045 1045 1045
core_rooted_certificate rooted1046 1046 1046
core_rooted_certificate rooted1047 1047 1047
core_rooted_certificate rooted1048 1048 1048
core_rooted_certificate rooted1049 1050 1049
core_rooted_certificate rooted1051 1052 1051
core_rooted_certificate rooted1053 1054 1053
core_rooted_certificate rooted1055 1056 1055
core_rooted_certificate rooted1057 1058 1057
core_rooted_certificate rooted1059 1060 1059
core_rooted_certificate rooted1061 1062 1061
core_rooted_certificate rooted1063 1064 1063
core_rooted_certificate rooted1065 1066 1065
core_rooted_certificate rooted1067 1068 1067
core_rooted_certificate rooted1069 1070 1069
core_rooted_certificate rooted1071 1072 1071
core_rooted_certificate rooted1073 1074 1073
core_rooted_certificate rooted1075 1077 1075
core_rooted_certificate rooted1078 1080 1078
core_rooted_certificate rooted1081 1083 1081
core_rooted_certificate rooted1084 1086 1084
core_rooted_certificate rooted1087 1087 1087

theorem rootedPairGroups_checked : rootedPairGroups.all (fun g => Nat.ble (rootedPairTotal g.2)
    (g.1*(g.1-1)/2+1)) = true := by
  simp only [rootedPairGroups,List.all_cons,List.all_nil,Bool.and_eq_true_iff]
  and_intros
  · exact rooted1042
  · exact rooted1043
  · exact rooted1044
  · exact rooted1045
  · exact rooted1046
  · exact rooted1047
  · exact rooted1048
  · exact rooted1049
  · exact rooted1051
  · exact rooted1053
  · exact rooted1055
  · exact rooted1057
  · exact rooted1059
  · exact rooted1061
  · exact rooted1063
  · exact rooted1065
  · exact rooted1067
  · exact rooted1069
  · exact rooted1071
  · exact rooted1073
  · exact rooted1075
  · exact rooted1078
  · exact rooted1081
  · exact rooted1084
  · exact rooted1087
  all_goals rfl

#print axioms rootedPairGroups_checked

end Erdos272.Nonstarred.Cutoff820.WindowArithmetic
