import Init

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber

/-- Count the divisors up to each possible separation. -/
def ranks (g : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => ranks g k + (if g % (k+1) = 0 then 1 else 0)

def dominates (g h : Nat) : Nat → Bool
  | 0 => true
  | k+1 => Nat.ble (ranks g (k+1)) (ranks h (k+1)) && dominates g h k

def candidate (g : Nat) := if g < 840 then 420 else 840

def rankRun : Nat → Nat → Bool
  | _, 0 => true
  | g, k+1 => (dominates g 720 32 || dominates g (candidate g) 32) && rankRun (g+1) k

theorem dominates_sound {g h k : Nat} (test : dominates g h k) :
    ∀ i ≤ k, ranks g i ≤ ranks h i := by
  induction k with
  | zero =>
    intro i hi
    rw [Nat.eq_zero_of_le_zero hi]
    exact Nat.le_refl _
  | succ k ih =>
    rw [dominates, Bool.and_eq_true] at test
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl|hl
    · exact Nat.le_of_ble_eq_true test.1
    exact ih test.2 i (Nat.le_of_lt_succ hl)

theorem rankRun_sound {l k : Nat} (test : rankRun l k) (g : Nat)
    (hl : l ≤ g) (hk : g < l+k) :
    dominates g 720 32 || dominates g (candidate g) 32 := by
  induction k generalizing l with
  | zero => omega
  | succ k ih =>
    rw [rankRun,Bool.and_eq_true] at test
    rcases Nat.eq_or_lt_of_le hl with rfl|hlt
    · exact test.1
    exact ih test.2 hlt (by omega)

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

private theorem joinRuns {a b c : Nat} (x : rankRun a b) (y : rankRun (a+b) c) :
    rankRun a (b+c) := by
  induction b generalizing a with
  | zero => rw [Nat.zero_add]; exact y
  | succ b ih =>
    rw [rankRun, Bool.and_eq_true] at x
    rw [Nat.succ_add,rankRun,Bool.and_eq_true]
    exact ⟨x.1,ih x.2 (by rw [show a+1+b = a+(b+1) by omega]; exact y)⟩

theorem all_ranks : rankRun 1 998 = true :=
  (joinRuns (a := 1) (b := 499) (c := 499)
    (joinRuns (a := 1) (b := 249) (c := 250)
    (joinRuns (a := 1) (b := 124) (c := 125)
    (joinRuns (a := 1) (b := 62) (c := 62)
    (joinRuns (a := 1) (b := 31) (c := 31)
    (by decide +kernel : rankRun 1 31 = true)
    (by decide +kernel : rankRun 32 31 = true))
    (joinRuns (a := 63) (b := 31) (c := 31)
    (by decide +kernel : rankRun 63 31 = true)
    (by decide +kernel : rankRun 94 31 = true)))
    (joinRuns (a := 125) (b := 62) (c := 63)
    (joinRuns (a := 125) (b := 31) (c := 31)
    (by decide +kernel : rankRun 125 31 = true)
    (by decide +kernel : rankRun 156 31 = true))
    (joinRuns (a := 187) (b := 31) (c := 32)
    (by decide +kernel : rankRun 187 31 = true)
    (by decide +kernel : rankRun 218 32 = true))))
    (joinRuns (a := 250) (b := 125) (c := 125)
    (joinRuns (a := 250) (b := 62) (c := 63)
    (joinRuns (a := 250) (b := 31) (c := 31)
    (by decide +kernel : rankRun 250 31 = true)
    (by decide +kernel : rankRun 281 31 = true))
    (joinRuns (a := 312) (b := 31) (c := 32)
    (by decide +kernel : rankRun 312 31 = true)
    (by decide +kernel : rankRun 343 32 = true)))
    (joinRuns (a := 375) (b := 62) (c := 63)
    (joinRuns (a := 375) (b := 31) (c := 31)
    (by decide +kernel : rankRun 375 31 = true)
    (by decide +kernel : rankRun 406 31 = true))
    (joinRuns (a := 437) (b := 31) (c := 32)
    (by decide +kernel : rankRun 437 31 = true)
    (by decide +kernel : rankRun 468 32 = true)))))
    (joinRuns (a := 500) (b := 249) (c := 250)
    (joinRuns (a := 500) (b := 124) (c := 125)
    (joinRuns (a := 500) (b := 62) (c := 62)
    (joinRuns (a := 500) (b := 31) (c := 31)
    (by decide +kernel : rankRun 500 31 = true)
    (by decide +kernel : rankRun 531 31 = true))
    (joinRuns (a := 562) (b := 31) (c := 31)
    (by decide +kernel : rankRun 562 31 = true)
    (by decide +kernel : rankRun 593 31 = true)))
    (joinRuns (a := 624) (b := 62) (c := 63)
    (joinRuns (a := 624) (b := 31) (c := 31)
    (by decide +kernel : rankRun 624 31 = true)
    (by decide +kernel : rankRun 655 31 = true))
    (joinRuns (a := 686) (b := 31) (c := 32)
    (by decide +kernel : rankRun 686 31 = true)
    (by decide +kernel : rankRun 717 32 = true))))
    (joinRuns (a := 749) (b := 125) (c := 125)
    (joinRuns (a := 749) (b := 62) (c := 63)
    (joinRuns (a := 749) (b := 31) (c := 31)
    (by decide +kernel : rankRun 749 31 = true)
    (by decide +kernel : rankRun 780 31 = true))
    (joinRuns (a := 811) (b := 31) (c := 32)
    (by decide +kernel : rankRun 811 31 = true)
    (by decide +kernel : rankRun 842 32 = true)))
    (joinRuns (a := 874) (b := 62) (c := 63)
    (joinRuns (a := 874) (b := 31) (c := 31)
    (by decide +kernel : rankRun 874 31 = true)
    (by decide +kernel : rankRun 905 31 = true))
    (joinRuns (a := 936) (b := 31) (c := 32)
    (by decide +kernel : rankRun 936 31 = true)
    (by decide +kernel : rankRun 967 32 = true))))))

#print axioms all_ranks
end Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber
