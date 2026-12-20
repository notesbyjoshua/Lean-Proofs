import Nonstarred.Cutoff820.AllOrders.FiberData
import Nonstarred.Cutoff820.AllOrders.FiberSteps
import Nonstarred.Cutoff820.AllOrders.NormalizedSupply

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber

def choose2 (t : ℕ) := t*(t-1)/2
def choose3 (t : ℕ) := (t^3+2*t-3*t^2)/6

def allowance (n a : ℕ) :=
  if n < 1000 then nonunit n a + maxGap a (n-1)
  else min (nonunit n 4) (nonunit n a + choose3 a)

def headerOK (b : Label) (n : ℕ) : Bool :=
  decide (b.goal*n^2 ≤ scale*(choose2 n - allowance n b.box.a))

/-- Work on one closed range of orders. This is independent of the
outer subdivision of prices. All calls at the same order use the same
ordinary and genuine stocks. -/
def every (test : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | l, k+1 => test l && every test (l+1) k

theorem every_sound {f : ℕ → Bool} {l k n : ℕ}
    (hc : every f l k) (hl : l ≤ n) (hn : n < l+k) : f n := by
  induction k generalizing l with
  | zero => omega
  | succ k ih =>
    rw [every,Bool.and_eq_true] at hc
    rcases eq_or_lt_of_le hl with rfl|ht
    · exact hc.1
    exact ih hc.2 ht (by omega)

def headerRange (b : Label) := every (headerOK b) b.box.l (b.box.N+1-b.box.l)

structure Table where
  weights : ℕ → ℕ
  fees : ℕ → ℕ → ℕ
  low : ℕ → ℕ → ℕ

def Interval.last (i : Interval) (q : Box) (a : ℕ) :=
  if a = i.stage then i.j else min 7 (q.a/2)

def Interval.pick (i : Interval) (a k : ℕ) : Bool :=
  i.mask.testBit (6*a+k-1)

def Interval.slotCap (i : Interval) (q : Box) (t : Table) (a k Y : ℕ) :=
  backCap (i.pick a) (t.low a) Y k (i.last q a-k)

def Table.weight (t : Table) (q : Box) (n j : ℕ) :=
  t.weights j + (n-q.l)*(q.B+(q.A-1)*(q.A-1))

def Table.stage (t : Table) (q : Box) (i : Interval) (n a : ℕ) : Stage :=
  ⟨if a = 0 then n else slot n q.B, t.weight q n, t.fees (if a = 0 then q.a else q.b),
    fun k => i.slotCap q t a k (t.weight q n 1)⟩

def Interval.band (i : Interval) (n a : ℕ) : Band :=
  ⟨left i.p n, right i.e n (fourStock n), choose2 n-allowance n a,
    i.u,tripleRaw n i.u⟩

def compareAt (q : Box) (i : Interval) (t : Table) (n : ℕ) : Bool :=
  let b := i.band n q.a
  if b.hi < b.lo then true else
    let v := b.run (t.stage q i n 0) (t.weight q n 1) (i.last q 0)
    v.good || (decide (i.stage = 1) && (b.run (t.stage q i n 1) v.Y i.j).good)

def passes (q : Box) (i : Interval) (t : Table) :=
  every (compareAt q i t) q.l (q.N+1-q.l)

theorem cap_sound {q : Box} {i : Interval} {t : Table} {a k Y : ℕ} {L : ℕ → ℕ}
    (hl : Monotone L) (hy : ∀ j, L j ≤ Y)
    (h : ∀ j, 1 ≤ j → j < i.last q a → i.pick a j → L j ≤ t.low a j)
    (hk : 1 ≤ k) (hj : k < i.last q a) : L k ≤ i.slotCap q t a k Y := by
  apply back_bound hl hy
  intro j h₁ h₂
  exact h j (by omega) (by omega)

theorem passes_sound {q : Box} {i : Interval} {t : Table} {n r s P C : ℕ}
    {L L' : ℕ → ℕ} (h : passes q i t) (hi : q.inside n r s)
    (hp : left i.p n ≤ P) (hb : P ≤ right i.e n (fourStock n))
    (hy : C ≤ t.weight q n 1)
    (h₀ : Valid (i.band n q.a) (t.stage q i n 0) P C (i.last q 0) L)
    (h₁ : i.stage = 1 → Valid (i.band n q.a) (t.stage q i n 1) P C i.j L') :
    P+C ≤ choose2 n-allowance n q.a := by
  have ht := every_sound h hi.1 (by have := hi.2.1; omega)
  have he : ¬(i.band n q.a).hi < (i.band n q.a).lo := not_lt.mpr (hp.trans hb)
  simp only [compareAt,if_neg he,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ht
  have hv := run_sound h₀ hp hb hy (le_refl _)
  rcases ht with hg|⟨hs,hg⟩
  · exact hv.good hg
  exact (run_sound (h₁ hs) hp hb hv.count (le_refl _)).good hg

end Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber
