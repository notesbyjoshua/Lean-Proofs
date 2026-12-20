import Nonstarred.Cutoff820.AllOrders.PitchData
namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Primitive.Drift

def den := 30030*30030

def raw (a : Nat) : List Nat → Nat → Int
  | [], d => ((a%d * (den / (d*d)) : Nat) : Int)
  | p::ps, d => raw a ps d - raw a ps (Nat.lcm d p)

def good (a : Nat) :=
  let t := 10000 * raw a [2,3,5,7,11,13] 1
  decide (t ≤ 852 * (den : Int)) && decide (-(5114 * (den : Int)) ≤ t)

set_option maxRecDepth 8192
set_option maxHeartbeats 40000000

private theorem drift0 : First.every (fun a => good (a+0)) 49 = true := by decide +kernel
private theorem drift50 : First.every (fun a => good (a+50)) 49 = true := by decide +kernel
private theorem drift100 : First.every (fun a => good (a+100)) 49 = true := by decide +kernel
private theorem drift150 : First.every (fun a => good (a+150)) 49 = true := by decide +kernel
private theorem drift200 : First.every (fun a => good (a+200)) 49 = true := by decide +kernel
private theorem drift250 : First.every (fun a => good (a+250)) 49 = true := by decide +kernel
private theorem drift300 : First.every (fun a => good (a+300)) 49 = true := by decide +kernel
private theorem drift350 : First.every (fun a => good (a+350)) 49 = true := by decide +kernel
private theorem drift400 : First.every (fun a => good (a+400)) 49 = true := by decide +kernel
private theorem drift450 : First.every (fun a => good (a+450)) 49 = true := by decide +kernel
private theorem drift500 : First.every (fun a => good (a+500)) 49 = true := by decide +kernel
private theorem drift550 : First.every (fun a => good (a+550)) 49 = true := by decide +kernel
private theorem drift600 : First.every (fun a => good (a+600)) 49 = true := by decide +kernel
private theorem drift650 : First.every (fun a => good (a+650)) 49 = true := by decide +kernel
private theorem drift700 : First.every (fun a => good (a+700)) 49 = true := by decide +kernel
private theorem drift750 : First.every (fun a => good (a+750)) 49 = true := by decide +kernel
private theorem drift800 : First.every (fun a => good (a+800)) 49 = true := by decide +kernel
private theorem drift850 : First.every (fun a => good (a+850)) 49 = true := by decide +kernel
private theorem drift900 : First.every (fun a => good (a+900)) 49 = true := by decide +kernel
private theorem drift950 : First.every (fun a => good (a+950)) 49 = true := by decide +kernel
private theorem drift1000 : First.every (fun a => good (a+1000)) 49 = true := by decide +kernel
private theorem drift1050 : First.every (fun a => good (a+1050)) 49 = true := by decide +kernel
private theorem drift1100 : First.every (fun a => good (a+1100)) 49 = true := by decide +kernel
private theorem drift1150 : First.every (fun a => good (a+1150)) 49 = true := by decide +kernel
private theorem drift1200 : First.every (fun a => good (a+1200)) 49 = true := by decide +kernel
private theorem drift1250 : First.every (fun a => good (a+1250)) 49 = true := by decide +kernel
private theorem drift1300 : First.every (fun a => good (a+1300)) 49 = true := by decide +kernel
private theorem drift1350 : First.every (fun a => good (a+1350)) 49 = true := by decide +kernel
private theorem drift1400 : First.every (fun a => good (a+1400)) 49 = true := by decide +kernel
private theorem drift1450 : First.every (fun a => good (a+1450)) 49 = true := by decide +kernel
private theorem drift1500 : First.every (fun a => good (a+1500)) 49 = true := by decide +kernel
private theorem drift1550 : First.every (fun a => good (a+1550)) 49 = true := by decide +kernel

private theorem check (a : Nat) (h : a ≤ 1599) : good a = true := by
  by_cases h0 : a ≤ 49
  · have h' := First.every_ok _ _ drift0 (a-0) (by omega)
    rwa [show a-0+0 = a by omega] at h'
  by_cases h50 : a ≤ 99
  · have h' := First.every_ok _ _ drift50 (a-50) (by omega)
    rwa [show a-50+50 = a by omega] at h'
  by_cases h100 : a ≤ 149
  · have h' := First.every_ok _ _ drift100 (a-100) (by omega)
    rwa [show a-100+100 = a by omega] at h'
  by_cases h150 : a ≤ 199
  · have h' := First.every_ok _ _ drift150 (a-150) (by omega)
    rwa [show a-150+150 = a by omega] at h'
  by_cases h200 : a ≤ 249
  · have h' := First.every_ok _ _ drift200 (a-200) (by omega)
    rwa [show a-200+200 = a by omega] at h'
  by_cases h250 : a ≤ 299
  · have h' := First.every_ok _ _ drift250 (a-250) (by omega)
    rwa [show a-250+250 = a by omega] at h'
  by_cases h300 : a ≤ 349
  · have h' := First.every_ok _ _ drift300 (a-300) (by omega)
    rwa [show a-300+300 = a by omega] at h'
  by_cases h350 : a ≤ 399
  · have h' := First.every_ok _ _ drift350 (a-350) (by omega)
    rwa [show a-350+350 = a by omega] at h'
  by_cases h400 : a ≤ 449
  · have h' := First.every_ok _ _ drift400 (a-400) (by omega)
    rwa [show a-400+400 = a by omega] at h'
  by_cases h450 : a ≤ 499
  · have h' := First.every_ok _ _ drift450 (a-450) (by omega)
    rwa [show a-450+450 = a by omega] at h'
  by_cases h500 : a ≤ 549
  · have h' := First.every_ok _ _ drift500 (a-500) (by omega)
    rwa [show a-500+500 = a by omega] at h'
  by_cases h550 : a ≤ 599
  · have h' := First.every_ok _ _ drift550 (a-550) (by omega)
    rwa [show a-550+550 = a by omega] at h'
  by_cases h600 : a ≤ 649
  · have h' := First.every_ok _ _ drift600 (a-600) (by omega)
    rwa [show a-600+600 = a by omega] at h'
  by_cases h650 : a ≤ 699
  · have h' := First.every_ok _ _ drift650 (a-650) (by omega)
    rwa [show a-650+650 = a by omega] at h'
  by_cases h700 : a ≤ 749
  · have h' := First.every_ok _ _ drift700 (a-700) (by omega)
    rwa [show a-700+700 = a by omega] at h'
  by_cases h750 : a ≤ 799
  · have h' := First.every_ok _ _ drift750 (a-750) (by omega)
    rwa [show a-750+750 = a by omega] at h'
  by_cases h800 : a ≤ 849
  · have h' := First.every_ok _ _ drift800 (a-800) (by omega)
    rwa [show a-800+800 = a by omega] at h'
  by_cases h850 : a ≤ 899
  · have h' := First.every_ok _ _ drift850 (a-850) (by omega)
    rwa [show a-850+850 = a by omega] at h'
  by_cases h900 : a ≤ 949
  · have h' := First.every_ok _ _ drift900 (a-900) (by omega)
    rwa [show a-900+900 = a by omega] at h'
  by_cases h950 : a ≤ 999
  · have h' := First.every_ok _ _ drift950 (a-950) (by omega)
    rwa [show a-950+950 = a by omega] at h'
  by_cases h1000 : a ≤ 1049
  · have h' := First.every_ok _ _ drift1000 (a-1000) (by omega)
    rwa [show a-1000+1000 = a by omega] at h'
  by_cases h1050 : a ≤ 1099
  · have h' := First.every_ok _ _ drift1050 (a-1050) (by omega)
    rwa [show a-1050+1050 = a by omega] at h'
  by_cases h1100 : a ≤ 1149
  · have h' := First.every_ok _ _ drift1100 (a-1100) (by omega)
    rwa [show a-1100+1100 = a by omega] at h'
  by_cases h1150 : a ≤ 1199
  · have h' := First.every_ok _ _ drift1150 (a-1150) (by omega)
    rwa [show a-1150+1150 = a by omega] at h'
  by_cases h1200 : a ≤ 1249
  · have h' := First.every_ok _ _ drift1200 (a-1200) (by omega)
    rwa [show a-1200+1200 = a by omega] at h'
  by_cases h1250 : a ≤ 1299
  · have h' := First.every_ok _ _ drift1250 (a-1250) (by omega)
    rwa [show a-1250+1250 = a by omega] at h'
  by_cases h1300 : a ≤ 1349
  · have h' := First.every_ok _ _ drift1300 (a-1300) (by omega)
    rwa [show a-1300+1300 = a by omega] at h'
  by_cases h1350 : a ≤ 1399
  · have h' := First.every_ok _ _ drift1350 (a-1350) (by omega)
    rwa [show a-1350+1350 = a by omega] at h'
  by_cases h1400 : a ≤ 1449
  · have h' := First.every_ok _ _ drift1400 (a-1400) (by omega)
    rwa [show a-1400+1400 = a by omega] at h'
  by_cases h1450 : a ≤ 1499
  · have h' := First.every_ok _ _ drift1450 (a-1450) (by omega)
    rwa [show a-1450+1450 = a by omega] at h'
  by_cases h1500 : a ≤ 1549
  · have h' := First.every_ok _ _ drift1500 (a-1500) (by omega)
    rwa [show a-1500+1500 = a by omega] at h'
  by_cases h1550 : a ≤ 1599
  · have h' := First.every_ok _ _ drift1550 (a-1550) (by omega)
    rwa [show a-1550+1550 = a by omega] at h'
  omega

theorem bounds (a : Nat) (h : a ≤ 1599) :
    10000 * raw a [2,3,5,7,11,13] 1 ≤ 852 * (den : Int) ∧
    -(5114 * (den : Int)) ≤ 10000 * raw a [2,3,5,7,11,13] 1 := by
  have hh := check a h
  simpa only [good,Bool.and_eq_true,decide_eq_true_eq] using hh

#print axioms bounds
end Erdos272.Nonstarred.Cutoff820.AllOrders.Primitive.Drift
