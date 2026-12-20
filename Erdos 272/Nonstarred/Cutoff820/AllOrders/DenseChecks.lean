import Lean.Elab.Tactic.Omega
namespace Erdos272.Nonstarred.Cutoff820.AllOrders.DenseChecks

def cap (n d : Nat) := ((n-1)/d+2)^2/4-3
def save (c d : Nat) := cap 841 d - (((c-1)/d+1)*((841-c)/d+1))
def addUp (f : Nat → Nat) (k : Nat) : Nat := Nat.rec 0 (fun i t => t + f (i+1)) k
def test (n : Nat) :=
  let s := 17*(n-1)/200
  addUp (cap n) ((n-1)/2) + s*(n-2) + (3*n-5) ≤
    n*(n-1)/2 + 1 + s*(s-1)/2 + (if n = 841 then 42 else 0)
instance (n : Nat) : Decidable (test n) := by unfold test; infer_instance

def sweep (P : Nat → Prop) [DecidablePred P] (k : Nat) : Bool :=
  Nat.rec (decide (P 0)) (fun i t => t && decide (P (i+1))) k

theorem swept (P : Nat → Prop) [DecidablePred P] (k : Nat) (h : sweep P k = true)
    (i : Nat) (hi : i ≤ k) : P i := by
  induction k with
  | zero =>
    have e : i = 0 := by omega
    subst i
    exact of_decide_eq_true h
  | succ k ih =>
    change (sweep P k && decide (P (k+1))) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨h₁,h₂⟩ := h
    by_cases he : i = k+1
    · rw [he]; exact of_decide_eq_true h₂
    · exact ih h₁ (by omega)

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
theorem saved (c : Nat) (hc : c ≤ 841) :
    42 ≤ addUp (fun i => save c (12+i)) 13 := by
  apply swept (fun x => 42 ≤ addUp (fun i => save x (12+i)) 13) 841 _ c hc
  decide +kernel

private theorem b820 : sweep (fun x => test (820+x)) 9 = true := by decide +kernel
private theorem b830 : sweep (fun x => test (830+x)) 9 = true := by decide +kernel
private theorem b840 : sweep (fun x => test (840+x)) 9 = true := by decide +kernel
private theorem b850 : sweep (fun x => test (850+x)) 9 = true := by decide +kernel
private theorem b860 : sweep (fun x => test (860+x)) 9 = true := by decide +kernel
private theorem b870 : sweep (fun x => test (870+x)) 9 = true := by decide +kernel
private theorem b880 : sweep (fun x => test (880+x)) 9 = true := by decide +kernel
private theorem b890 : sweep (fun x => test (890+x)) 9 = true := by decide +kernel
private theorem b900 : sweep (fun x => test (900+x)) 9 = true := by decide +kernel
private theorem b910 : sweep (fun x => test (910+x)) 9 = true := by decide +kernel
private theorem b920 : sweep (fun x => test (920+x)) 9 = true := by decide +kernel
private theorem b930 : sweep (fun x => test (930+x)) 9 = true := by decide +kernel
private theorem b940 : sweep (fun x => test (940+x)) 9 = true := by decide +kernel
private theorem b950 : sweep (fun x => test (950+x)) 9 = true := by decide +kernel
private theorem b960 : sweep (fun x => test (960+x)) 9 = true := by decide +kernel
private theorem b970 : sweep (fun x => test (970+x)) 9 = true := by decide +kernel
private theorem b980 : sweep (fun x => test (980+x)) 9 = true := by decide +kernel
private theorem b990 : sweep (fun x => test (990+x)) 9 = true := by decide +kernel
private theorem b1000 : sweep (fun x => test (1000+x)) 9 = true := by decide +kernel
private theorem b1010 : sweep (fun x => test (1010+x)) 9 = true := by decide +kernel
private theorem b1020 : sweep (fun x => test (1020+x)) 9 = true := by decide +kernel
private theorem b1030 : sweep (fun x => test (1030+x)) 9 = true := by decide +kernel
private theorem b1040 : sweep (fun x => test (1040+x)) 9 = true := by decide +kernel
private theorem b1050 : sweep (fun x => test (1050+x)) 9 = true := by decide +kernel
private theorem b1060 : sweep (fun x => test (1060+x)) 9 = true := by decide +kernel
private theorem b1070 : sweep (fun x => test (1070+x)) 9 = true := by decide +kernel
private theorem b1080 : sweep (fun x => test (1080+x)) 9 = true := by decide +kernel
private theorem b1090 : sweep (fun x => test (1090+x)) 9 = true := by decide +kernel
private theorem b1100 : sweep (fun x => test (1100+x)) 9 = true := by decide +kernel
private theorem b1110 : sweep (fun x => test (1110+x)) 9 = true := by decide +kernel
private theorem b1120 : sweep (fun x => test (1120+x)) 9 = true := by decide +kernel
private theorem b1130 : sweep (fun x => test (1130+x)) 9 = true := by decide +kernel
private theorem b1140 : sweep (fun x => test (1140+x)) 9 = true := by decide +kernel
private theorem b1150 : sweep (fun x => test (1150+x)) 9 = true := by decide +kernel
private theorem b1160 : sweep (fun x => test (1160+x)) 9 = true := by decide +kernel
private theorem b1170 : sweep (fun x => test (1170+x)) 9 = true := by decide +kernel
private theorem b1180 : sweep (fun x => test (1180+x)) 9 = true := by decide +kernel
private theorem b1190 : sweep (fun x => test (1190+x)) 9 = true := by decide +kernel
private theorem b1200 : sweep (fun x => test (1200+x)) 9 = true := by decide +kernel
private theorem b1210 : sweep (fun x => test (1210+x)) 9 = true := by decide +kernel
private theorem b1220 : sweep (fun x => test (1220+x)) 9 = true := by decide +kernel
private theorem b1230 : sweep (fun x => test (1230+x)) 9 = true := by decide +kernel
private theorem b1240 : sweep (fun x => test (1240+x)) 9 = true := by decide +kernel
private theorem b1250 : sweep (fun x => test (1250+x)) 9 = true := by decide +kernel
private theorem b1260 : sweep (fun x => test (1260+x)) 9 = true := by decide +kernel
private theorem b1270 : sweep (fun x => test (1270+x)) 9 = true := by decide +kernel
private theorem b1280 : sweep (fun x => test (1280+x)) 9 = true := by decide +kernel
private theorem b1290 : sweep (fun x => test (1290+x)) 9 = true := by decide +kernel
private theorem b1300 : sweep (fun x => test (1300+x)) 9 = true := by decide +kernel
private theorem b1310 : sweep (fun x => test (1310+x)) 9 = true := by decide +kernel
private theorem b1320 : sweep (fun x => test (1320+x)) 9 = true := by decide +kernel
private theorem b1330 : sweep (fun x => test (1330+x)) 9 = true := by decide +kernel
private theorem b1340 : sweep (fun x => test (1340+x)) 9 = true := by decide +kernel

theorem all_test (n : Nat) (hn : 820 ≤ n) (hu : n < 1350) : test n := by
  by_cases h820 : n < 830
  · have h := swept _ _ b820 (n-820) (by omega)
    rwa [show 820+(n-820) = n by omega] at h
  by_cases h830 : n < 840
  · have h := swept _ _ b830 (n-830) (by omega)
    rwa [show 830+(n-830) = n by omega] at h
  by_cases h840 : n < 850
  · have h := swept _ _ b840 (n-840) (by omega)
    rwa [show 840+(n-840) = n by omega] at h
  by_cases h850 : n < 860
  · have h := swept _ _ b850 (n-850) (by omega)
    rwa [show 850+(n-850) = n by omega] at h
  by_cases h860 : n < 870
  · have h := swept _ _ b860 (n-860) (by omega)
    rwa [show 860+(n-860) = n by omega] at h
  by_cases h870 : n < 880
  · have h := swept _ _ b870 (n-870) (by omega)
    rwa [show 870+(n-870) = n by omega] at h
  by_cases h880 : n < 890
  · have h := swept _ _ b880 (n-880) (by omega)
    rwa [show 880+(n-880) = n by omega] at h
  by_cases h890 : n < 900
  · have h := swept _ _ b890 (n-890) (by omega)
    rwa [show 890+(n-890) = n by omega] at h
  by_cases h900 : n < 910
  · have h := swept _ _ b900 (n-900) (by omega)
    rwa [show 900+(n-900) = n by omega] at h
  by_cases h910 : n < 920
  · have h := swept _ _ b910 (n-910) (by omega)
    rwa [show 910+(n-910) = n by omega] at h
  by_cases h920 : n < 930
  · have h := swept _ _ b920 (n-920) (by omega)
    rwa [show 920+(n-920) = n by omega] at h
  by_cases h930 : n < 940
  · have h := swept _ _ b930 (n-930) (by omega)
    rwa [show 930+(n-930) = n by omega] at h
  by_cases h940 : n < 950
  · have h := swept _ _ b940 (n-940) (by omega)
    rwa [show 940+(n-940) = n by omega] at h
  by_cases h950 : n < 960
  · have h := swept _ _ b950 (n-950) (by omega)
    rwa [show 950+(n-950) = n by omega] at h
  by_cases h960 : n < 970
  · have h := swept _ _ b960 (n-960) (by omega)
    rwa [show 960+(n-960) = n by omega] at h
  by_cases h970 : n < 980
  · have h := swept _ _ b970 (n-970) (by omega)
    rwa [show 970+(n-970) = n by omega] at h
  by_cases h980 : n < 990
  · have h := swept _ _ b980 (n-980) (by omega)
    rwa [show 980+(n-980) = n by omega] at h
  by_cases h990 : n < 1000
  · have h := swept _ _ b990 (n-990) (by omega)
    rwa [show 990+(n-990) = n by omega] at h
  by_cases h1000 : n < 1010
  · have h := swept _ _ b1000 (n-1000) (by omega)
    rwa [show 1000+(n-1000) = n by omega] at h
  by_cases h1010 : n < 1020
  · have h := swept _ _ b1010 (n-1010) (by omega)
    rwa [show 1010+(n-1010) = n by omega] at h
  by_cases h1020 : n < 1030
  · have h := swept _ _ b1020 (n-1020) (by omega)
    rwa [show 1020+(n-1020) = n by omega] at h
  by_cases h1030 : n < 1040
  · have h := swept _ _ b1030 (n-1030) (by omega)
    rwa [show 1030+(n-1030) = n by omega] at h
  by_cases h1040 : n < 1050
  · have h := swept _ _ b1040 (n-1040) (by omega)
    rwa [show 1040+(n-1040) = n by omega] at h
  by_cases h1050 : n < 1060
  · have h := swept _ _ b1050 (n-1050) (by omega)
    rwa [show 1050+(n-1050) = n by omega] at h
  by_cases h1060 : n < 1070
  · have h := swept _ _ b1060 (n-1060) (by omega)
    rwa [show 1060+(n-1060) = n by omega] at h
  by_cases h1070 : n < 1080
  · have h := swept _ _ b1070 (n-1070) (by omega)
    rwa [show 1070+(n-1070) = n by omega] at h
  by_cases h1080 : n < 1090
  · have h := swept _ _ b1080 (n-1080) (by omega)
    rwa [show 1080+(n-1080) = n by omega] at h
  by_cases h1090 : n < 1100
  · have h := swept _ _ b1090 (n-1090) (by omega)
    rwa [show 1090+(n-1090) = n by omega] at h
  by_cases h1100 : n < 1110
  · have h := swept _ _ b1100 (n-1100) (by omega)
    rwa [show 1100+(n-1100) = n by omega] at h
  by_cases h1110 : n < 1120
  · have h := swept _ _ b1110 (n-1110) (by omega)
    rwa [show 1110+(n-1110) = n by omega] at h
  by_cases h1120 : n < 1130
  · have h := swept _ _ b1120 (n-1120) (by omega)
    rwa [show 1120+(n-1120) = n by omega] at h
  by_cases h1130 : n < 1140
  · have h := swept _ _ b1130 (n-1130) (by omega)
    rwa [show 1130+(n-1130) = n by omega] at h
  by_cases h1140 : n < 1150
  · have h := swept _ _ b1140 (n-1140) (by omega)
    rwa [show 1140+(n-1140) = n by omega] at h
  by_cases h1150 : n < 1160
  · have h := swept _ _ b1150 (n-1150) (by omega)
    rwa [show 1150+(n-1150) = n by omega] at h
  by_cases h1160 : n < 1170
  · have h := swept _ _ b1160 (n-1160) (by omega)
    rwa [show 1160+(n-1160) = n by omega] at h
  by_cases h1170 : n < 1180
  · have h := swept _ _ b1170 (n-1170) (by omega)
    rwa [show 1170+(n-1170) = n by omega] at h
  by_cases h1180 : n < 1190
  · have h := swept _ _ b1180 (n-1180) (by omega)
    rwa [show 1180+(n-1180) = n by omega] at h
  by_cases h1190 : n < 1200
  · have h := swept _ _ b1190 (n-1190) (by omega)
    rwa [show 1190+(n-1190) = n by omega] at h
  by_cases h1200 : n < 1210
  · have h := swept _ _ b1200 (n-1200) (by omega)
    rwa [show 1200+(n-1200) = n by omega] at h
  by_cases h1210 : n < 1220
  · have h := swept _ _ b1210 (n-1210) (by omega)
    rwa [show 1210+(n-1210) = n by omega] at h
  by_cases h1220 : n < 1230
  · have h := swept _ _ b1220 (n-1220) (by omega)
    rwa [show 1220+(n-1220) = n by omega] at h
  by_cases h1230 : n < 1240
  · have h := swept _ _ b1230 (n-1230) (by omega)
    rwa [show 1230+(n-1230) = n by omega] at h
  by_cases h1240 : n < 1250
  · have h := swept _ _ b1240 (n-1240) (by omega)
    rwa [show 1240+(n-1240) = n by omega] at h
  by_cases h1250 : n < 1260
  · have h := swept _ _ b1250 (n-1250) (by omega)
    rwa [show 1250+(n-1250) = n by omega] at h
  by_cases h1260 : n < 1270
  · have h := swept _ _ b1260 (n-1260) (by omega)
    rwa [show 1260+(n-1260) = n by omega] at h
  by_cases h1270 : n < 1280
  · have h := swept _ _ b1270 (n-1270) (by omega)
    rwa [show 1270+(n-1270) = n by omega] at h
  by_cases h1280 : n < 1290
  · have h := swept _ _ b1280 (n-1280) (by omega)
    rwa [show 1280+(n-1280) = n by omega] at h
  by_cases h1290 : n < 1300
  · have h := swept _ _ b1290 (n-1290) (by omega)
    rwa [show 1290+(n-1290) = n by omega] at h
  by_cases h1300 : n < 1310
  · have h := swept _ _ b1300 (n-1300) (by omega)
    rwa [show 1300+(n-1300) = n by omega] at h
  by_cases h1310 : n < 1320
  · have h := swept _ _ b1310 (n-1310) (by omega)
    rwa [show 1310+(n-1310) = n by omega] at h
  by_cases h1320 : n < 1330
  · have h := swept _ _ b1320 (n-1320) (by omega)
    rwa [show 1320+(n-1320) = n by omega] at h
  by_cases h1330 : n < 1340
  · have h := swept _ _ b1330 (n-1330) (by omega)
    rwa [show 1330+(n-1330) = n by omega] at h
  by_cases h1340 : n < 1350
  · have h := swept _ _ b1340 (n-1340) (by omega)
    rwa [show 1340+(n-1340) = n by omega] at h
  omega
#print axioms all_test
#print axioms saved
end Erdos272.Nonstarred.Cutoff820.AllOrders.DenseChecks
