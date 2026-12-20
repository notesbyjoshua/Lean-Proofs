import Nonstarred.Cutoff820.AllOrders.FiberPacking

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber.Pitch

variable {w D Y N k d t u v z b X off : ℕ}

/-- Squared test for the positive root. Saturated subtraction also
rejects proposed bounds below the midpoint. -/
def rootTest (w D Y : ℕ) : Bool :=
  let y := 2*w-1+D
  let a := 2*Y+2-y
  decide (w ≤ Y) && decide (y*y-4*w*(w-1) < a*a)

theorem root_sound (h : rootTest w D Y) : rootCap w D ≤ Y := by
  simp only [rootTest,Bool.and_eq_true,decide_eq_true_eq] at h
  have := Nat.sqrt_lt.mpr h.2
  simp only [rootCap]
  omega

def restrictedTest (N k d t u v z b Y : ℕ) : Bool :=
  let c := (PitchPack.capacity N d-t+1)/(k-t+1)
  let w := siteLimit N k d t*z
  let g := min (labelLimit N k d t) (b*c)
  let D := offBudget u v w z t g
  decide (b*(c*z) ≤ Y) || decide (c*z+D ≤ Y) || rootTest w D Y

theorem restricted_sound (h : restrictedTest N k d t u v z b Y) :
    restrictedCap N k d t u v z b ≤ Y := by
  simp only [restrictedTest,Bool.or_eq_true,decide_eq_true_eq] at h
  simp only [restrictedCap,min_le_iff]
  rcases h with (h|h)|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  exact Or.inr (Or.inr (root_sound h))

def removalTest (N k d t u X v b Y : ℕ) : Bool :=
  let c := (PitchPack.capacity N d-t+1)/(k-t+1)
  let F := siteLimit N k d t*X
  decide (b*(c*X) ≤ Y) || (decide (F ≤ Y) &&
    restrictedTest N k d t u u (min X (v+u)) b (Y-F))

theorem removal_sound (h : removalTest N k d (cliqueWidth d u) u X v b Y) :
    removalCap N k d u X v b ≤ Y := by
  simp only [removalTest,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  simp only [removalCap,min_le_iff]
  rcases h with h|⟨ha,hb⟩
  · exact Or.inl h
  have := restricted_sound hb
  right
  omega

def splitTest (N k d t u X v b off Y : ℕ) : Bool :=
  removalTest N k d t u X v b Y ||
    (decide (off ≤ Y) && restrictedTest N k d t u (u-1) (min X v) (b-1) off &&
      removalTest N k d t u X v 1 (Y-off) &&
      restrictedTest N k d t u u (min X (v+u)) b Y)

theorem split_sound (h : splitTest N k d (cliqueWidth d u) u X v b off Y) :
    splitCap N k d u X v b ≤ Y := by
  simp only [splitTest,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  simp only [splitCap,min_le_iff,max_le_iff]
  rcases h with h|⟨⟨⟨ho,hr⟩,hm⟩,hc⟩
  · exact Or.inl (removal_sound h)
  have := Nat.add_le_add (removal_sound hm) (restricted_sound hr)
  exact Or.inr ⟨restricted_sound hc,this.trans (by omega)⟩

#print axioms root_sound
#print axioms restricted_sound
#print axioms removal_sound
#print axioms split_sound

end Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber.Pitch
