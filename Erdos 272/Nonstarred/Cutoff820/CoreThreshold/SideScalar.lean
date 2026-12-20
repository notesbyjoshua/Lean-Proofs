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

private def checkBlock (b : ℕ) :=
  (List.range' (10*b) (if b = 73 then 5 else 10)).all goodSide

private theorem block15 : checkBlock 15 = true := by decide +kernel
private theorem block16 : checkBlock 16 = true := by decide +kernel
private theorem block17 : checkBlock 17 = true := by decide +kernel
private theorem block18 : checkBlock 18 = true := by decide +kernel
private theorem block19 : checkBlock 19 = true := by decide +kernel
private theorem block20 : checkBlock 20 = true := by decide +kernel
private theorem block21 : checkBlock 21 = true := by decide +kernel
private theorem block22 : checkBlock 22 = true := by decide +kernel
private theorem block23 : checkBlock 23 = true := by decide +kernel
private theorem block24 : checkBlock 24 = true := by decide +kernel
private theorem block25 : checkBlock 25 = true := by decide +kernel
private theorem block26 : checkBlock 26 = true := by decide +kernel
private theorem block27 : checkBlock 27 = true := by decide +kernel
private theorem block28 : checkBlock 28 = true := by decide +kernel
private theorem block29 : checkBlock 29 = true := by decide +kernel
private theorem block30 : checkBlock 30 = true := by decide +kernel
private theorem block31 : checkBlock 31 = true := by decide +kernel
private theorem block32 : checkBlock 32 = true := by decide +kernel
private theorem block33 : checkBlock 33 = true := by decide +kernel
private theorem block34 : checkBlock 34 = true := by decide +kernel
private theorem block35 : checkBlock 35 = true := by decide +kernel
private theorem block36 : checkBlock 36 = true := by decide +kernel
private theorem block37 : checkBlock 37 = true := by decide +kernel
private theorem block38 : checkBlock 38 = true := by decide +kernel
private theorem block39 : checkBlock 39 = true := by decide +kernel
private theorem block40 : checkBlock 40 = true := by decide +kernel
private theorem block41 : checkBlock 41 = true := by decide +kernel
private theorem block42 : checkBlock 42 = true := by decide +kernel
private theorem block43 : checkBlock 43 = true := by decide +kernel
private theorem block44 : checkBlock 44 = true := by decide +kernel
private theorem block45 : checkBlock 45 = true := by decide +kernel
private theorem block46 : checkBlock 46 = true := by decide +kernel
private theorem block47 : checkBlock 47 = true := by decide +kernel
private theorem block48 : checkBlock 48 = true := by decide +kernel
private theorem block49 : checkBlock 49 = true := by decide +kernel
private theorem block50 : checkBlock 50 = true := by decide +kernel
private theorem block51 : checkBlock 51 = true := by decide +kernel
private theorem block52 : checkBlock 52 = true := by decide +kernel
private theorem block53 : checkBlock 53 = true := by decide +kernel
private theorem block54 : checkBlock 54 = true := by decide +kernel
private theorem block55 : checkBlock 55 = true := by decide +kernel
private theorem block56 : checkBlock 56 = true := by decide +kernel
private theorem block57 : checkBlock 57 = true := by decide +kernel
private theorem block58 : checkBlock 58 = true := by decide +kernel
private theorem block59 : checkBlock 59 = true := by decide +kernel
private theorem block60 : checkBlock 60 = true := by decide +kernel
private theorem block61 : checkBlock 61 = true := by decide +kernel
private theorem block62 : checkBlock 62 = true := by decide +kernel
private theorem block63 : checkBlock 63 = true := by decide +kernel
private theorem block64 : checkBlock 64 = true := by decide +kernel
private theorem block65 : checkBlock 65 = true := by decide +kernel
private theorem block66 : checkBlock 66 = true := by decide +kernel
private theorem block67 : checkBlock 67 = true := by decide +kernel
private theorem block68 : checkBlock 68 = true := by decide +kernel
private theorem block69 : checkBlock 69 = true := by decide +kernel
private theorem block70 : checkBlock 70 = true := by decide +kernel
private theorem block71 : checkBlock 71 = true := by decide +kernel
private theorem block72 : checkBlock 72 = true := by decide +kernel
private theorem block73 : checkBlock 73 = true := by decide +kernel

private theorem blocks (b : ℕ) (hl : 15 ≤ b) (hb : b < 74) : checkBlock b = true := by
  interval_cases b
  · exact block15
  · exact block16
  · exact block17
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22
  · exact block23
  · exact block24
  · exact block25
  · exact block26
  · exact block27
  · exact block28
  · exact block29
  · exact block30
  · exact block31
  · exact block32
  · exact block33
  · exact block34
  · exact block35
  · exact block36
  · exact block37
  · exact block38
  · exact block39
  · exact block40
  · exact block41
  · exact block42
  · exact block43
  · exact block44
  · exact block45
  · exact block46
  · exact block47
  · exact block48
  · exact block49
  · exact block50
  · exact block51
  · exact block52
  · exact block53
  · exact block54
  · exact block55
  · exact block56
  · exact block57
  · exact block58
  · exact block59
  · exact block60
  · exact block61
  · exact block62
  · exact block63
  · exact block64
  · exact block65
  · exact block66
  · exact block67
  · exact block68
  · exact block69
  · exact block70
  · exact block71
  · exact block72
  · exact block73

private theorem sides {m : ℕ} (hl : 150 ≤ m) (hm : m < 735) :
    goodSide m = true := by
  have h := blocks (m/10) (by omega) (by omega)
  unfold checkBlock at h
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
