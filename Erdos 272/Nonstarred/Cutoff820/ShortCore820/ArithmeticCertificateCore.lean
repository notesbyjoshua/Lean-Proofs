import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.List.Basic
import Lean.Elab.Term

namespace Erdos272.Nonstarred.Cutoff820.WindowCertificate

def divisionCheck (x d q : ℕ) : Bool :=
  Nat.ble (q*d) x && Nat.blt x ((q+1)*d)

theorem divisionCheck_sound {x d q : ℕ} (h : divisionCheck x d q = true) :
    x/d = q := by
  obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
  exact Nat.div_eq_of_lt_le ((Iff.of_eq Nat.ble_eq).mp hl) ((Iff.of_eq Nat.blt_eq).mp hr)

private def squareRootCheck (x q : ℕ) : Bool :=
  Nat.ble (q*q) x && Nat.blt x ((q+1)*(q+1))

private theorem squareRootCheck_sound {x q : ℕ} (h : squareRootCheck x q = true) :
    x.sqrt = q := by
  obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
  exact (Nat.eq_sqrt.mpr ⟨(Iff.of_eq Nat.ble_eq).mp hl,(Iff.of_eq Nat.blt_eq).mp hr⟩).symm

structure QuotientRow where
  d : ℕ
  q : ℕ
  next : ℕ
  stock : ℕ
  bandStock : ℕ

private def canonicalRow (N d : ℕ) : QuotientRow :=
  let q := N/d
  ⟨d,q,N/(d+1),(q+2)^2/4,(d+2)^2/4⟩

private def rowCheck (N d : ℕ) (r : QuotientRow) : Bool :=
  r.d == d && divisionCheck N d r.q && divisionCheck N (d+1) r.next &&
    divisionCheck ((r.q+2)^2) 4 r.stock && divisionCheck ((d+2)^2) 4 r.bandStock

private theorem rowCheck_sound {N d : ℕ} {r : QuotientRow} (h : rowCheck N d r = true) :
    r = canonicalRow N d := by
  simp only [rowCheck,Bool.and_eq_true_iff,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hd,hq⟩,hn⟩,hs⟩,hb⟩ := h
  cases r
  simp only [canonicalRow,QuotientRow.mk.injEq]
  exact ⟨hd,(divisionCheck_sound hq).symm,(divisionCheck_sound hn).symm,
    (by rw [divisionCheck_sound hq]; exact (divisionCheck_sound hs).symm),
    (divisionCheck_sound hb).symm⟩

private def rowsCheck (N : ℕ) (d : ℕ) : List QuotientRow → Bool
  | [] => true
  | r :: rs => rowCheck N d r && rowsCheck N (d+1) rs

private theorem rowsCheck_sound {N d : ℕ} {rs : List QuotientRow}
    (h : rowsCheck N d rs = true) :
    rs = (List.range' d rs.length).map (canonicalRow N) := by
  induction rs generalizing d with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨hr,hs⟩ := Bool.and_eq_true_iff.mp h
    rw [List.length_cons,List.range'_succ,List.map_cons,rowCheck_sound hr,← ih hs]

structure Board where
  m : ℕ
  pairCap : ℕ
  cap : ℕ
  prime : ℕ
  rows : List QuotientRow

def boardCheck (n : ℕ) (b : Board) : Bool :=
  let N := n-1
  squareRootCheck N b.m && divisionCheck N 2 b.pairCap &&
    Nat.ble (400*b.cap*b.cap) (729*n) && Nat.blt (729*n) (400*(b.cap+1)*(b.cap+1)) &&
    divisionCheck (17*N) 10 b.prime && b.rows.length == b.m && rowsCheck N 1 b.rows

def genuineValue (b : Board) : ℕ :=
  (b.rows.map (fun r => r.stock-3)).sum +
    (b.rows.map (fun r => (min b.pairCap r.q-max b.m r.next)*(r.bandStock-3))).sum

def exceptionValue (n : ℕ) (b : Board) : ℕ :=
  2*((b.rows.tail.map (fun r => r.q)).sum +
    (b.rows.map (fun r => (min (n-1) r.q-max b.m r.next)*r.d)).sum) + b.prime

def quotientSum (N a b : ℕ) (f : ℕ → ℕ) : ℕ :=
  let m := N.sqrt
  ((List.range' a (m+1-a)).map (fun d => f (N/d))).sum +
    ((List.range' 1 m).map (fun q => (min b (N/q)-max m (N/(q+1)))*f q)).sum

set_option maxRecDepth 4096 in
theorem boardCheck_sound {n : ℕ} {b : Board} (hn : 820 ≤ n) (h : boardCheck n b = true) :
    genuineValue b = quotientSum (n-1) 1 ((n-1)/2) (fun q => (q+2)^2/4-3) ∧
    exceptionValue n b = 2*quotientSum (n-1) 2 (n-1) id+17*(n-1)/10 ∧
    b.cap = Nat.sqrt (729*n/400) := by
  simp only [boardCheck,Bool.and_eq_true_iff,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hm,hpair⟩,hl⟩,hr⟩,hp⟩,hlen⟩,hrows⟩ := h
  have hm' := squareRootCheck_sound hm
  have hp' := divisionCheck_sound hp
  have hpair' := divisionCheck_sound hpair
  have hrows' := rowsCheck_sound hrows
  rw [hlen,← hm'] at hrows'
  have hmpos : 0 < (n-1).sqrt := Nat.sqrt_pos.mpr (by omega)
  have htail : (List.range' 1 (n-1).sqrt).tail = List.range' 2 ((n-1).sqrt-1) := by
    conv_lhs => rw [show (n-1).sqrt=((n-1).sqrt-1)+1 by omega,List.range'_succ]
    rfl
  refine ⟨?_,?_,?_⟩
  · simp only [genuineValue,hrows',← hm',← hpair',quotientSum,List.map_map,Function.comp_def,
      canonicalRow,Nat.add_sub_cancel]
  · have hmcorrect : (n-1).sqrt+1-2 = (n-1).sqrt-1 := by omega
    simp only [exceptionValue,hrows',← List.map_tail,htail,← hm',← hp',
      quotientSum,hmcorrect,List.map_map,Function.comp_def,canonicalRow,id_eq]
  · apply Nat.eq_sqrt.mpr
    constructor
    · apply (Nat.le_div_iff_mul_le (by decide : 0 < 400)).mpr
      have hlo := (Iff.of_eq Nat.ble_eq).mp hl
      rw [Nat.mul_comm (b.cap*b.cap) 400,← Nat.mul_assoc]
      exact hlo
    · apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 400)).mpr
      have hhi := (Iff.of_eq Nat.blt_eq).mp hr
      rw [Nat.mul_comm ((b.cap+1)*(b.cap+1)) 400,← Nat.mul_assoc]
      exact hhi

end Erdos272.Nonstarred.Cutoff820.WindowCertificate

namespace Erdos272.Nonstarred.Cutoff820.WindowArithmetic

open WindowCertificate

abbrev quotientSum := WindowCertificate.quotientSum

def genuine (n : ℕ) : ℕ :=
  quotientSum (n-1) 1 ((n-1)/2) (fun q => (q+2)^2/4-3)

def exceptions (n : ℕ) : ℕ :=
  2*quotientSum (n-1) 2 (n-1) id + 17*(n-1)/10

def omitterCap (n : ℕ) : ℕ := Nat.sqrt (729*n/400)

def total (n t : ℕ) : ℕ :=
  genuine n+(omitterCap n+3*t-2)*n+t*exceptions n

def rootedPairTotal (n : ℕ) : ℕ :=
  genuine n+(omitterCap n+4)*n+3*exceptions n+omitterCap n

private def budgetDivisionCheck (x d q : ℕ) : Bool :=
  if d == 0 then q == 0 else divisionCheck x d q

private theorem budgetDivisionCheck_sound {x d q : ℕ} (h : budgetDivisionCheck x d q = true) :
    x/d = q := by
  by_cases hd : d = 0
  · subst d
    change (q == 0) = true at h
    rw [Nat.div_zero,beq_iff_eq.mp h]
  · apply divisionCheck_sound
    simpa only [budgetDivisionCheck,beq_iff_eq,if_neg hd] using h

theorem checked_total {n t lo lossDiv pairs loss : ℕ} {b : Board}
    (hn : 820 ≤ n) (hb : boardCheck n b = true)
    (hp : divisionCheck (lo*(lo-1)) 2 pairs = true)
    (hl : budgetDivisionCheck (lo^2) lossDiv loss = true)
    (h : Nat.ble (genuineValue b+(b.cap+3*t-2)*n+t*exceptionValue n b)
        (pairs+1+loss) = true) :
    Nat.ble (total n t) (lo*(lo-1)/2+1+lo^2/lossDiv) = true := by
  obtain ⟨hg,he,hc⟩ := boardCheck_sound hn hb
  rw [divisionCheck_sound hp,budgetDivisionCheck_sound hl]
  simpa only [hg,he,hc,total,genuine,exceptions,omitterCap] using h

theorem checked_rooted_pair_total {n lo pairs : ℕ} {b : Board}
    (hn : 820 ≤ n) (hb : boardCheck n b = true)
    (hp : divisionCheck (lo*(lo-1)) 2 pairs = true)
    (h : Nat.ble (genuineValue b+(b.cap+4)*n+3*exceptionValue n b+b.cap)
        (pairs+1) = true) :
    Nat.ble (rootedPairTotal n) (lo*(lo-1)/2+1) = true := by
  obtain ⟨hg,he,hc⟩ := boardCheck_sound hn hb
  rw [divisionCheck_sound hp]
  simpa only [hg,he,hc,rootedPairTotal,genuine,exceptions,omitterCap] using h

def pairCoreGroups : List (ℕ × ℕ) :=
  [(820,820), (821,821), (822,822), (823,824), (825,826), (827,828),
   (829,830), (831,832), (833,834), (835,836), (837,838), (839,840),
   (841,842), (843,844), (845,846), (847,848), (849,851), (852,854),
   (855,858), (859,862), (863,866), (867,870), (871,875), (876,879),
   (880,884), (885,889), (890,894), (895,900), (901,906), (907,913),
   (914,920), (921,927), (928,935), (936,944), (945,953), (954,963),
   (964,973), (974,984), (985,996), (997,1009), (1010,1022), (1023,1036),
   (1037,1052), (1053,1068), (1069,1086), (1087,1105), (1106,1125), (1126,1147),
   (1148,1170), (1171,1195), (1196,1221), (1222,1250), (1251,1280), (1281,1313),
   (1314,1348), (1349,1349)]

def tripleCoreGroups : List (ℕ × ℕ) :=
  [(1088,1088), (1089,1089), (1090,1090), (1091,1091), (1092,1092), (1093,1093),
   (1094,1094), (1095,1095), (1096,1096), (1097,1098), (1099,1100), (1101,1102),
   (1103,1104), (1105,1106), (1107,1108), (1109,1110), (1111,1112), (1113,1114),
   (1115,1116), (1117,1118), (1119,1120), (1121,1122), (1123,1125), (1126,1128),
   (1129,1131), (1132,1134), (1135,1138), (1139,1142), (1143,1146), (1147,1151),
   (1152,1156), (1157,1161), (1162,1166), (1167,1172), (1173,1178), (1179,1185),
   (1186,1192), (1193,1200), (1201,1209), (1210,1218), (1219,1227), (1228,1237),
   (1238,1248), (1249,1260), (1261,1272), (1273,1285), (1286,1299), (1300,1314),
   (1315,1330), (1331,1347), (1348,1349)]

def enclosedCoreGroups : List (ℕ × ℕ) :=
  [(820,825), (826,831), (832,837), (838,844), (845,851), (852,859),
   (860,868), (869,877), (878,887), (888,898), (899,910), (911,923),
   (924,937), (938,952), (953,968), (969,986), (987,1007), (1008,1029),
   (1030,1053), (1054,1079), (1080,1087)]

def rootedPairGroups : List (ℕ × ℕ) :=
  [(1042,1042), (1043,1043), (1044,1044), (1045,1045), (1046,1046), (1047,1047), (1048,1048),
   (1049,1050), (1051,1052), (1053,1054), (1055,1056), (1057,1058), (1059,1060), (1061,1062),
   (1063,1064), (1065,1066), (1067,1068), (1069,1070), (1071,1072), (1073,1074), (1075,1077),
   (1078,1080), (1081,1083), (1084,1086), (1087,1087)]

#print axioms WindowCertificate.boardCheck_sound
#print axioms checked_total
#print axioms checked_rooted_pair_total

end Erdos272.Nonstarred.Cutoff820.WindowArithmetic
