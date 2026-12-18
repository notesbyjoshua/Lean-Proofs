import Nonstarred.Cutoff820.ShortCore820.ArithmeticCertificateSyntax

namespace Erdos272.Nonstarred.Cutoff820.WindowArithmetic

open WindowCertificate

core_total_certificate triple1088 1088 1088 3 0
core_total_certificate triple1089 1089 1089 3 0
core_total_certificate triple1090 1090 1090 3 0
core_total_certificate triple1091 1091 1091 3 0
core_total_certificate triple1092 1092 1092 3 0
core_total_certificate triple1093 1093 1093 3 0
core_total_certificate triple1094 1094 1094 3 0
core_total_certificate triple1095 1095 1095 3 0
core_total_certificate triple1096 1096 1096 3 0
core_total_certificate triple1097 1098 1097 3 0
core_total_certificate triple1099 1100 1099 3 0
core_total_certificate triple1101 1102 1101 3 0
core_total_certificate triple1103 1104 1103 3 0
core_total_certificate triple1105 1106 1105 3 0
core_total_certificate triple1107 1108 1107 3 0
core_total_certificate triple1109 1110 1109 3 0
core_total_certificate triple1111 1112 1111 3 0
core_total_certificate triple1113 1114 1113 3 0
core_total_certificate triple1115 1116 1115 3 0
core_total_certificate triple1117 1118 1117 3 0
core_total_certificate triple1119 1120 1119 3 0
core_total_certificate triple1121 1122 1121 3 0
core_total_certificate triple1123 1125 1123 3 0
core_total_certificate triple1126 1128 1126 3 0
core_total_certificate triple1129 1131 1129 3 0
core_total_certificate triple1132 1134 1132 3 0
core_total_certificate triple1135 1138 1135 3 0
core_total_certificate triple1139 1142 1139 3 0
core_total_certificate triple1143 1146 1143 3 0
core_total_certificate triple1147 1151 1147 3 0
core_total_certificate triple1152 1156 1152 3 0
core_total_certificate triple1157 1161 1157 3 0
core_total_certificate triple1162 1166 1162 3 0
core_total_certificate triple1167 1172 1167 3 0
core_total_certificate triple1173 1178 1173 3 0
core_total_certificate triple1179 1185 1179 3 0
core_total_certificate triple1186 1192 1186 3 0
core_total_certificate triple1193 1200 1193 3 0
core_total_certificate triple1201 1209 1201 3 0
core_total_certificate triple1210 1218 1210 3 0
core_total_certificate triple1219 1227 1219 3 0
core_total_certificate triple1228 1237 1228 3 0
core_total_certificate triple1238 1248 1238 3 0
core_total_certificate triple1249 1260 1249 3 0
core_total_certificate triple1261 1272 1261 3 0
core_total_certificate triple1273 1285 1273 3 0
core_total_certificate triple1286 1299 1286 3 0
core_total_certificate triple1300 1314 1300 3 0
core_total_certificate triple1315 1330 1315 3 0
core_total_certificate triple1331 1347 1331 3 0
core_total_certificate triple1348 1349 1348 3 0

theorem tripleCoreGroups_checked : tripleCoreGroups.all (fun g => Nat.ble (total g.2 3)
    (g.1*(g.1-1)/2+1+g.1^2/0)) = true := by
  simp only [tripleCoreGroups,List.all_cons,List.all_nil,Bool.and_eq_true_iff]
  and_intros
  · exact triple1088
  · exact triple1089
  · exact triple1090
  · exact triple1091
  · exact triple1092
  · exact triple1093
  · exact triple1094
  · exact triple1095
  · exact triple1096
  · exact triple1097
  · exact triple1099
  · exact triple1101
  · exact triple1103
  · exact triple1105
  · exact triple1107
  · exact triple1109
  · exact triple1111
  · exact triple1113
  · exact triple1115
  · exact triple1117
  · exact triple1119
  · exact triple1121
  · exact triple1123
  · exact triple1126
  · exact triple1129
  · exact triple1132
  · exact triple1135
  · exact triple1139
  · exact triple1143
  · exact triple1147
  · exact triple1152
  · exact triple1157
  · exact triple1162
  · exact triple1167
  · exact triple1173
  · exact triple1179
  · exact triple1186
  · exact triple1193
  · exact triple1201
  · exact triple1210
  · exact triple1219
  · exact triple1228
  · exact triple1238
  · exact triple1249
  · exact triple1261
  · exact triple1273
  · exact triple1286
  · exact triple1300
  · exact triple1315
  · exact triple1331
  · exact triple1348
  all_goals rfl

#print axioms tripleCoreGroups_checked

end Erdos272.Nonstarred.Cutoff820.WindowArithmetic
