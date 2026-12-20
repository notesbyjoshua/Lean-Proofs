import Nonstarred.Cutoff820.CoreThreshold.StrictScalar

namespace Erdos272.Nonstarred.Cutoff820

def wideSum (m : ℕ) : ℕ :=
  tally (fun g => if m % g = 0 then if g+m < 1080 then strictTau g else 0 else 0) m

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def checkWideBlock (b : ℕ) :=
  (List.range' (10*b) 10).all (fun m => Nat.ble (wideSum m) 188)

private theorem wideBlock0 : checkWideBlock 0 = true := by decide +kernel
private theorem wideBlock1 : checkWideBlock 1 = true := by decide +kernel
private theorem wideBlock2 : checkWideBlock 2 = true := by decide +kernel
private theorem wideBlock3 : checkWideBlock 3 = true := by decide +kernel
private theorem wideBlock4 : checkWideBlock 4 = true := by decide +kernel
private theorem wideBlock5 : checkWideBlock 5 = true := by decide +kernel
private theorem wideBlock6 : checkWideBlock 6 = true := by decide +kernel
private theorem wideBlock7 : checkWideBlock 7 = true := by decide +kernel
private theorem wideBlock8 : checkWideBlock 8 = true := by decide +kernel
private theorem wideBlock9 : checkWideBlock 9 = true := by decide +kernel
private theorem wideBlock10 : checkWideBlock 10 = true := by decide +kernel
private theorem wideBlock11 : checkWideBlock 11 = true := by decide +kernel
private theorem wideBlock12 : checkWideBlock 12 = true := by decide +kernel
private theorem wideBlock13 : checkWideBlock 13 = true := by decide +kernel
private theorem wideBlock14 : checkWideBlock 14 = true := by decide +kernel
private theorem wideBlock15 : checkWideBlock 15 = true := by decide +kernel
private theorem wideBlock16 : checkWideBlock 16 = true := by decide +kernel
private theorem wideBlock17 : checkWideBlock 17 = true := by decide +kernel
private theorem wideBlock18 : checkWideBlock 18 = true := by decide +kernel
private theorem wideBlock19 : checkWideBlock 19 = true := by decide +kernel
private theorem wideBlock20 : checkWideBlock 20 = true := by decide +kernel
private theorem wideBlock21 : checkWideBlock 21 = true := by decide +kernel
private theorem wideBlock22 : checkWideBlock 22 = true := by decide +kernel
private theorem wideBlock23 : checkWideBlock 23 = true := by decide +kernel
private theorem wideBlock24 : checkWideBlock 24 = true := by decide +kernel
private theorem wideBlock25 : checkWideBlock 25 = true := by decide +kernel
private theorem wideBlock26 : checkWideBlock 26 = true := by decide +kernel
private theorem wideBlock27 : checkWideBlock 27 = true := by decide +kernel
private theorem wideBlock28 : checkWideBlock 28 = true := by decide +kernel
private theorem wideBlock29 : checkWideBlock 29 = true := by decide +kernel
private theorem wideBlock30 : checkWideBlock 30 = true := by decide +kernel
private theorem wideBlock31 : checkWideBlock 31 = true := by decide +kernel
private theorem wideBlock32 : checkWideBlock 32 = true := by decide +kernel
private theorem wideBlock33 : checkWideBlock 33 = true := by decide +kernel
private theorem wideBlock34 : checkWideBlock 34 = true := by decide +kernel
private theorem wideBlock35 : checkWideBlock 35 = true := by decide +kernel
private theorem wideBlock36 : checkWideBlock 36 = true := by decide +kernel
private theorem wideBlock37 : checkWideBlock 37 = true := by decide +kernel
private theorem wideBlock38 : checkWideBlock 38 = true := by decide +kernel
private theorem wideBlock39 : checkWideBlock 39 = true := by decide +kernel
private theorem wideBlock40 : checkWideBlock 40 = true := by decide +kernel
private theorem wideBlock41 : checkWideBlock 41 = true := by decide +kernel
private theorem wideBlock42 : checkWideBlock 42 = true := by decide +kernel
private theorem wideBlock43 : checkWideBlock 43 = true := by decide +kernel
private theorem wideBlock44 : checkWideBlock 44 = true := by decide +kernel
private theorem wideBlock45 : checkWideBlock 45 = true := by decide +kernel
private theorem wideBlock46 : checkWideBlock 46 = true := by decide +kernel
private theorem wideBlock47 : checkWideBlock 47 = true := by decide +kernel
private theorem wideBlock48 : checkWideBlock 48 = true := by decide +kernel
private theorem wideBlock49 : checkWideBlock 49 = true := by decide +kernel
private theorem wideBlock50 : checkWideBlock 50 = true := by decide +kernel
private theorem wideBlock51 : checkWideBlock 51 = true := by decide +kernel
private theorem wideBlock52 : checkWideBlock 52 = true := by decide +kernel
private theorem wideBlock53 : checkWideBlock 53 = true := by decide +kernel
private theorem wideBlock54 : checkWideBlock 54 = true := by decide +kernel
private theorem wideBlock55 : checkWideBlock 55 = true := by decide +kernel
private theorem wideBlock56 : checkWideBlock 56 = true := by decide +kernel
private theorem wideBlock57 : checkWideBlock 57 = true := by decide +kernel
private theorem wideBlock58 : checkWideBlock 58 = true := by decide +kernel
private theorem wideBlock59 : checkWideBlock 59 = true := by decide +kernel
private theorem wideBlock60 : checkWideBlock 60 = true := by decide +kernel
private theorem wideBlock61 : checkWideBlock 61 = true := by decide +kernel
private theorem wideBlock62 : checkWideBlock 62 = true := by decide +kernel
private theorem wideBlock63 : checkWideBlock 63 = true := by decide +kernel
private theorem wideBlock64 : checkWideBlock 64 = true := by decide +kernel
private theorem wideBlock65 : checkWideBlock 65 = true := by decide +kernel
private theorem wideBlock66 : checkWideBlock 66 = true := by decide +kernel
private theorem wideBlock67 : checkWideBlock 67 = true := by decide +kernel
private theorem wideBlock68 : checkWideBlock 68 = true := by decide +kernel
private theorem wideBlock69 : checkWideBlock 69 = true := by decide +kernel
private theorem wideBlock70 : checkWideBlock 70 = true := by decide +kernel
private theorem wideBlock71 : checkWideBlock 71 = true := by decide +kernel
private theorem wideBlock72 : checkWideBlock 72 = true := by decide +kernel
private theorem wideBlock73 : checkWideBlock 73 = true := by decide +kernel
private theorem wideBlock74 : checkWideBlock 74 = true := by decide +kernel
private theorem wideBlock75 : checkWideBlock 75 = true := by decide +kernel
private theorem wideBlock76 : checkWideBlock 76 = true := by decide +kernel
private theorem wideBlock77 : checkWideBlock 77 = true := by decide +kernel
private theorem wideBlock78 : checkWideBlock 78 = true := by decide +kernel
private theorem wideBlock79 : checkWideBlock 79 = true := by decide +kernel
private theorem wideBlock80 : checkWideBlock 80 = true := by decide +kernel
private theorem wideBlock81 : checkWideBlock 81 = true := by decide +kernel
private theorem wideBlock82 : checkWideBlock 82 = true := by decide +kernel
private theorem wideBlock83 : checkWideBlock 83 = true := by decide +kernel
private theorem wideBlock84 : checkWideBlock 84 = true := by decide +kernel
private theorem wideBlock85 : checkWideBlock 85 = true := by decide +kernel
private theorem wideBlock86 : checkWideBlock 86 = true := by decide +kernel
private theorem wideBlock87 : checkWideBlock 87 = true := by decide +kernel
private theorem wideBlock88 : checkWideBlock 88 = true := by decide +kernel
private theorem wideBlock89 : checkWideBlock 89 = true := by decide +kernel

private theorem wideBlock90 : checkWideBlock 90 = true := by decide +kernel
private theorem wideBlock91 : checkWideBlock 91 = true := by decide +kernel
private theorem wideBlock92 : checkWideBlock 92 = true := by decide +kernel
private theorem wideBlock93 : checkWideBlock 93 = true := by decide +kernel
private theorem wideBlock94 : checkWideBlock 94 = true := by decide +kernel
private theorem wideBlock95 : checkWideBlock 95 = true := by decide +kernel
private theorem wideBlock96 : checkWideBlock 96 = true := by decide +kernel
private theorem wideBlock97 : checkWideBlock 97 = true := by decide +kernel
private theorem wideBlock98 : checkWideBlock 98 = true := by decide +kernel
private theorem wideBlock99 : checkWideBlock 99 = true := by decide +kernel
private theorem wideBlock100 : checkWideBlock 100 = true := by decide +kernel
private theorem wideBlock101 : checkWideBlock 101 = true := by decide +kernel
private theorem wideBlock102 : checkWideBlock 102 = true := by decide +kernel
private theorem wideBlock103 : checkWideBlock 103 = true := by decide +kernel
private theorem wideBlock104 : checkWideBlock 104 = true := by decide +kernel
private theorem wideBlock105 : checkWideBlock 105 = true := by decide +kernel
private theorem wideBlock106 : checkWideBlock 106 = true := by decide +kernel
private theorem wideBlock107 : checkWideBlock 107 = true := by decide +kernel

private theorem blocks (b : ℕ) (hb : b < 108) : checkWideBlock b = true := by
  interval_cases b
  · exact wideBlock0
  · exact wideBlock1
  · exact wideBlock2
  · exact wideBlock3
  · exact wideBlock4
  · exact wideBlock5
  · exact wideBlock6
  · exact wideBlock7
  · exact wideBlock8
  · exact wideBlock9
  · exact wideBlock10
  · exact wideBlock11
  · exact wideBlock12
  · exact wideBlock13
  · exact wideBlock14
  · exact wideBlock15
  · exact wideBlock16
  · exact wideBlock17
  · exact wideBlock18
  · exact wideBlock19
  · exact wideBlock20
  · exact wideBlock21
  · exact wideBlock22
  · exact wideBlock23
  · exact wideBlock24
  · exact wideBlock25
  · exact wideBlock26
  · exact wideBlock27
  · exact wideBlock28
  · exact wideBlock29
  · exact wideBlock30
  · exact wideBlock31
  · exact wideBlock32
  · exact wideBlock33
  · exact wideBlock34
  · exact wideBlock35
  · exact wideBlock36
  · exact wideBlock37
  · exact wideBlock38
  · exact wideBlock39
  · exact wideBlock40
  · exact wideBlock41
  · exact wideBlock42
  · exact wideBlock43
  · exact wideBlock44
  · exact wideBlock45
  · exact wideBlock46
  · exact wideBlock47
  · exact wideBlock48
  · exact wideBlock49
  · exact wideBlock50
  · exact wideBlock51
  · exact wideBlock52
  · exact wideBlock53
  · exact wideBlock54
  · exact wideBlock55
  · exact wideBlock56
  · exact wideBlock57
  · exact wideBlock58
  · exact wideBlock59
  · exact wideBlock60
  · exact wideBlock61
  · exact wideBlock62
  · exact wideBlock63
  · exact wideBlock64
  · exact wideBlock65
  · exact wideBlock66
  · exact wideBlock67
  · exact wideBlock68
  · exact wideBlock69
  · exact wideBlock70
  · exact wideBlock71
  · exact wideBlock72
  · exact wideBlock73
  · exact wideBlock74
  · exact wideBlock75
  · exact wideBlock76
  · exact wideBlock77
  · exact wideBlock78
  · exact wideBlock79
  · exact wideBlock80
  · exact wideBlock81
  · exact wideBlock82
  · exact wideBlock83
  · exact wideBlock84
  · exact wideBlock85
  · exact wideBlock86
  · exact wideBlock87
  · exact wideBlock88
  · exact wideBlock89
  · exact wideBlock90
  · exact wideBlock91
  · exact wideBlock92
  · exact wideBlock93
  · exact wideBlock94
  · exact wideBlock95
  · exact wideBlock96
  · exact wideBlock97
  · exact wideBlock98
  · exact wideBlock99
  · exact wideBlock100
  · exact wideBlock101
  · exact wideBlock102
  · exact wideBlock103
  · exact wideBlock104
  · exact wideBlock105
  · exact wideBlock106
  · exact wideBlock107

theorem wideSum_bound {m : ℕ} (hm : m < 1080) : wideSum m ≤ 188 := by
  have h := blocks (m/10) (by omega)
  unfold checkWideBlock at h
  exact Nat.le_of_ble_eq_true (List.all_eq_true.mp h m (List.mem_range'.mpr ⟨m%10,by omega,by omega⟩))

#print axioms wideSum_bound
end Erdos272.Nonstarred.Cutoff820
