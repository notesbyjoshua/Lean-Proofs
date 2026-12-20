import Nonstarred.Cutoff820.CoreThreshold.StrictScalar

namespace Erdos272.Nonstarred.Cutoff820

def sideTotal (a : ℕ) := tally (fun d => a/(d+1)) a

def sideCredit (n : ℕ) := if n = 821 then 760 else if n < 834 then 740 else 690

private def goodSide (a : ℕ) : Bool :=
  Nat.ble (100*sideTotal a+29212) (616*a) &&
    (Nat.blt 682 a || Nat.ble (100*sideTotal a+28650) (611*a))

private def goodBoard (n : ℕ) : Bool :=
  if n < 834 then Nat.ble (611*(n-1)+50*sideCredit n) (100*sideTotal (n-1)+57300)
  else Nat.ble (616*(n-1)+50*sideCredit n) (100*sideTotal (n-1)+58424)

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def checkSideBlock (b : ℕ) :=
  (List.range' (10*b) (if b = 73 then 5 else 10)).all goodSide

private theorem sideBlock15 : checkSideBlock 15 = true := by decide +kernel
private theorem sideBlock16 : checkSideBlock 16 = true := by decide +kernel
private theorem sideBlock17 : checkSideBlock 17 = true := by decide +kernel
private theorem sideBlock18 : checkSideBlock 18 = true := by decide +kernel
private theorem sideBlock19 : checkSideBlock 19 = true := by decide +kernel
private theorem sideBlock20 : checkSideBlock 20 = true := by decide +kernel
private theorem sideBlock21 : checkSideBlock 21 = true := by decide +kernel
private theorem sideBlock22 : checkSideBlock 22 = true := by decide +kernel
private theorem sideBlock23 : checkSideBlock 23 = true := by decide +kernel
private theorem sideBlock24 : checkSideBlock 24 = true := by decide +kernel
private theorem sideBlock25 : checkSideBlock 25 = true := by decide +kernel
private theorem sideBlock26 : checkSideBlock 26 = true := by decide +kernel
private theorem sideBlock27 : checkSideBlock 27 = true := by decide +kernel
private theorem sideBlock28 : checkSideBlock 28 = true := by decide +kernel
private theorem sideBlock29 : checkSideBlock 29 = true := by decide +kernel
private theorem sideBlock30 : checkSideBlock 30 = true := by decide +kernel
private theorem sideBlock31 : checkSideBlock 31 = true := by decide +kernel
private theorem sideBlock32 : checkSideBlock 32 = true := by decide +kernel
private theorem sideBlock33 : checkSideBlock 33 = true := by decide +kernel
private theorem sideBlock34 : checkSideBlock 34 = true := by decide +kernel
private theorem sideBlock35 : checkSideBlock 35 = true := by decide +kernel
private theorem sideBlock36 : checkSideBlock 36 = true := by decide +kernel
private theorem sideBlock37 : checkSideBlock 37 = true := by decide +kernel
private theorem sideBlock38 : checkSideBlock 38 = true := by decide +kernel
private theorem sideBlock39 : checkSideBlock 39 = true := by decide +kernel
private theorem sideBlock40 : checkSideBlock 40 = true := by decide +kernel
private theorem sideBlock41 : checkSideBlock 41 = true := by decide +kernel
private theorem sideBlock42 : checkSideBlock 42 = true := by decide +kernel
private theorem sideBlock43 : checkSideBlock 43 = true := by decide +kernel
private theorem sideBlock44 : checkSideBlock 44 = true := by decide +kernel
private theorem sideBlock45 : checkSideBlock 45 = true := by decide +kernel
private theorem sideBlock46 : checkSideBlock 46 = true := by decide +kernel
private theorem sideBlock47 : checkSideBlock 47 = true := by decide +kernel
private theorem sideBlock48 : checkSideBlock 48 = true := by decide +kernel
private theorem sideBlock49 : checkSideBlock 49 = true := by decide +kernel
private theorem sideBlock50 : checkSideBlock 50 = true := by decide +kernel
private theorem sideBlock51 : checkSideBlock 51 = true := by decide +kernel
private theorem sideBlock52 : checkSideBlock 52 = true := by decide +kernel
private theorem sideBlock53 : checkSideBlock 53 = true := by decide +kernel
private theorem sideBlock54 : checkSideBlock 54 = true := by decide +kernel
private theorem sideBlock55 : checkSideBlock 55 = true := by decide +kernel
private theorem sideBlock56 : checkSideBlock 56 = true := by decide +kernel
private theorem sideBlock57 : checkSideBlock 57 = true := by decide +kernel
private theorem sideBlock58 : checkSideBlock 58 = true := by decide +kernel
private theorem sideBlock59 : checkSideBlock 59 = true := by decide +kernel
private theorem sideBlock60 : checkSideBlock 60 = true := by decide +kernel
private theorem sideBlock61 : checkSideBlock 61 = true := by decide +kernel
private theorem sideBlock62 : checkSideBlock 62 = true := by decide +kernel
private theorem sideBlock63 : checkSideBlock 63 = true := by decide +kernel
private theorem sideBlock64 : checkSideBlock 64 = true := by decide +kernel
private theorem sideBlock65 : checkSideBlock 65 = true := by decide +kernel
private theorem sideBlock66 : checkSideBlock 66 = true := by decide +kernel
private theorem sideBlock67 : checkSideBlock 67 = true := by decide +kernel
private theorem sideBlock68 : checkSideBlock 68 = true := by decide +kernel
private theorem sideBlock69 : checkSideBlock 69 = true := by decide +kernel
private theorem sideBlock70 : checkSideBlock 70 = true := by decide +kernel
private theorem sideBlock71 : checkSideBlock 71 = true := by decide +kernel
private theorem sideBlock72 : checkSideBlock 72 = true := by decide +kernel
private theorem sideBlock73 : checkSideBlock 73 = true := by decide +kernel

private theorem blocks (b : ℕ) (hl : 15 ≤ b) (hb : b < 74) : checkSideBlock b = true := by
  interval_cases b
  · exact sideBlock15
  · exact sideBlock16
  · exact sideBlock17
  · exact sideBlock18
  · exact sideBlock19
  · exact sideBlock20
  · exact sideBlock21
  · exact sideBlock22
  · exact sideBlock23
  · exact sideBlock24
  · exact sideBlock25
  · exact sideBlock26
  · exact sideBlock27
  · exact sideBlock28
  · exact sideBlock29
  · exact sideBlock30
  · exact sideBlock31
  · exact sideBlock32
  · exact sideBlock33
  · exact sideBlock34
  · exact sideBlock35
  · exact sideBlock36
  · exact sideBlock37
  · exact sideBlock38
  · exact sideBlock39
  · exact sideBlock40
  · exact sideBlock41
  · exact sideBlock42
  · exact sideBlock43
  · exact sideBlock44
  · exact sideBlock45
  · exact sideBlock46
  · exact sideBlock47
  · exact sideBlock48
  · exact sideBlock49
  · exact sideBlock50
  · exact sideBlock51
  · exact sideBlock52
  · exact sideBlock53
  · exact sideBlock54
  · exact sideBlock55
  · exact sideBlock56
  · exact sideBlock57
  · exact sideBlock58
  · exact sideBlock59
  · exact sideBlock60
  · exact sideBlock61
  · exact sideBlock62
  · exact sideBlock63
  · exact sideBlock64
  · exact sideBlock65
  · exact sideBlock66
  · exact sideBlock67
  · exact sideBlock68
  · exact sideBlock69
  · exact sideBlock70
  · exact sideBlock71
  · exact sideBlock72
  · exact sideBlock73

private theorem sides {m : ℕ} (hl : 150 ≤ m) (hm : m < 735) :
    goodSide m = true := by
  have h := blocks (m/10) (by omega) (by omega)
  unfold checkSideBlock at h
  exact List.all_eq_true.mp h m (List.mem_range'.mpr ⟨m%10,by split <;> omega,by omega⟩)

private theorem boards : (List.range' 820 66).all goodBoard = true := by decide +kernel

theorem side_saving {a b n : ℕ} (hn : 820 ≤ n) (hh : n < 886)
    (ha : 150 ≤ a) (hb : 150 ≤ b) (he : a+b = n-1) :
    2*(sideTotal a+sideTotal b)+sideCredit n ≤ 2*sideTotal (n-1) := by
  have h1 := sides ha (by omega)
  have h2 := sides hb (by omega)
  have h3 := List.all_eq_true.mp boards n (List.mem_range'.mpr ⟨n-820,by omega,by omega⟩)
  unfold goodBoard at h3
  simp only [goodSide,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.blt_eq] at h1 h2
  split at h3 <;> have := Nat.le_of_ble_eq_true h3 <;> omega

#print axioms side_saving
end Erdos272.Nonstarred.Cutoff820
