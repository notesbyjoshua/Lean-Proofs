import Nonstarred.Cutoff820.AllOrders.NormalizedStock
import Nonstarred.Cutoff820.AllOrders.FiberColumns

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber

structure Interval where
  p : ℕ
  e : ℕ
  stage : ℕ
  j : ℕ
  u : ℕ
  mask : ℕ

def Interval.check (i : Interval) (q : Box) (p cap : ℕ) : Bool :=
  decide (i.p = p ∧ i.p < i.e ∧ i.e ≤ cap ∧ 7 ≤ q.a ∧
    i.stage ≤ (if q.N < 1000 then 1 else 0) ∧ 1 ≤ i.j ∧ i.j ≤ 7 ∧
    2*i.j ≤ (if i.stage = 0 then q.a else q.b) ∧ i.u ≤ 2*q.N ∧
    i.mask < 2^(6*i.stage+i.j-1) ∧
    (i.stage = 1 → i.mask % 64 < 2^(min 7 (q.a/2)-1)))

structure Label where
  box : Box
  start : ℕ
  cap : ℕ
  goal : ℕ
  W : ℕ
  intervals : List Interval
  stop : ℕ

def Label.initial (b : Label) := max b.start (b.goal-b.W)

def Label.header (b : Label) : Node :=
  ⟨b.box,b.start,b.cap,b.goal,b.W,[],b.initial⟩

def Label.chain (b : Label) : ℕ → List Interval → Bool
  | p, [] => decide (p = b.stop)
  | p, i::is => i.check b.box p b.cap && b.chain i.e is

def Label.check (b : Label) (q : Box) (p : ℕ) :=
  b.header.check q p && baseTest b.header && b.chain b.initial b.intervals

/-- The upper bound P ≤ S(n,4) is used both for the board-specific
integer fiber and for the normalized stock cap in the header. -/
structure Local (n P C T : ℕ) (b : Label) : Prop where
  stock : P ≤ fourStock n
  budget : b.goal*n^2 ≤ scale*T
  first : scale*C ≤ b.W*n^2
  intervals : ∀ i ∈ b.intervals, i.check b.box i.p b.cap →
    left i.p n ≤ P → P ≤ right i.e n (fourStock n) → P+C ≤ T

variable {n r s P C T p : ℕ} {q : Box} {b : Label}
def Ready (n r s P C T : ℕ) (b : Label) :=
  baseTest b.header → b.box.inside n r s → Local n P C T b

theorem chain_sound {is : List Interval} (hc : b.chain p is)
    (hp : suffix p (n^2) (scale*P)) (ho : P ≤ fourStock n)
    (hv : ∀ i ∈ is, i.check b.box i.p b.cap →
      left i.p n ≤ P → P ≤ right i.e n (fourStock n) → P+C ≤ T) :
    P+C ≤ T ∨ suffix b.stop (n^2) (scale*P) := by
  induction is generalizing p with
  | nil =>
    simp only [Label.chain,decide_eq_true_eq] at hc
    exact .inr (hc ▸ hp)
  | cons i is ih =>
    simp only [Label.chain,Bool.and_eq_true] at hc
    have he := hc.1
    simp only [Interval.check,decide_eq_true_eq] at he
    by_cases h : scale*P ≤ i.e*n^2
    · have hl : i.p*n^2 ≤ scale*P := by
        rw [he.1]
        rcases hp with rfl|hp
        · simp
        exact hp.le
      have hf := fiber_iff.mpr ⟨hl,ho,h⟩
      apply Or.inl
      exact hv i (by simp) (by rw [he.1]; exact hc.1) hf.1 hf.2
    exact ih hc.2 (.inr (by omega)) (fun k hk => hv k (List.mem_cons_of_mem _ hk))

inductive Cover where
  | empty (height : ℕ)
  | leaf (label : Label)
  | fork (label : Label) (axis : Axis) (mid : ℕ) (lo hi : Cover)

def Cover.check : Cover → Box → ℕ → Bool
  | .empty h, q, _ => q.height h && decide ((q.clip h).A < q.a ∨ h < (q.clip h).b)
  | .leaf b, q, p => b.check q p && decide (b.cap ≤ b.stop)
  | .fork b d m lo hi, q, p =>
      b.check q p && decide (b.stop < b.cap) && d.valid b.box m &&
      lo.check (d.left b.box m) b.stop && hi.check (d.right b.box m) b.stop

def Cover.all (f : Label → Prop) : Cover → Prop
  | .empty _ => True
  | .leaf b => f b
  | .fork b _ _ lo hi => f b ∧ lo.all f ∧ hi.all f

theorem label_sound (hc : b.check q p) (hi : q.inside n r s)
    (hr : r ≤ s) (hs : 400*s^2 < 729*n) (hp : suffix p (n^2) (scale*P))
    (hv : Ready n r s P C T b)
    (cap : baseTest b.header → b.box.l ≤ n → scale*fourStock n ≤ b.cap*n^2) :
    b.box.inside n r s ∧ (P+C ≤ T ∨ (b.stop < b.cap ∧ suffix b.stop (n^2) (scale*P))) := by
  simp only [Label.check,Bool.and_eq_true] at hc
  specialize hv hc.1.2
  have stock (h : b.box.inside n r s) : scale*P ≤ b.cap*n^2 :=
    (Nat.mul_le_mul_left scale (hv h).stock).trans (cap hc.1.2 h.1)
  have ha (h : b.header.box.inside n r s) :
      Supports b.header (n^2) (scale*P) (scale*C) (scale*T) :=
    ⟨(hv h).budget,stock h,(hv h).first,by simp [Label.header]⟩
  obtain ⟨hb,ht⟩ := node_sound hc.1.1 hi hr hs hp ha
  refine ⟨hb,?_⟩
  rcases ht with h|h
  · rw [← mul_add] at h
    exact .inl (Nat.le_of_mul_le_mul_left h (by decide : 0 < scale))
  rcases chain_sound hc.2 h.2 (hv hb).stock (hv hb).intervals with he|he
  · exact .inl he
  refine .inr ⟨?_,he⟩
  by_contra! hge
  have := (stock hb).trans (Nat.mul_le_mul_right (n^2) hge)
  have hh : 0 < b.cap := by
    have hc' := hc.1.1
    simp only [Node.check,Bool.and_eq_true,decide_eq_true_eq] at hc'
    exact hc'.1.2.2.2
  unfold suffix at he
  omega

theorem Cover.sound {t : Cover} (hc : t.check q p) (hi : q.inside n r s)
    (hr : r ≤ s) (hs : 400*s^2 < 729*n) (hp : suffix p (n^2) (scale*P))
    (ha : t.all (Ready n r s P C T)) : P+C ≤ T := by
  induction t generalizing q p with
  | empty h =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
    have ht := Box.clipped hi hr hs hc.1
    simp only [Box.inside,Box.clip] at ht hc
    omega
  | leaf b =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
    have := (label_sound hc.1 hi hr hs hp ha (fun h hl => cap_bound h hl)).2
    omega
  | fork b d m lo hi' il ir =>
    simp only [check,Bool.and_eq_true] at hc
    change Ready _ _ _ _ _ _ b ∧ _ at ha
    obtain ⟨hb,h⟩ := label_sound hc.1.1.1.1 hi hr hs hp ha.1 (fun h hl => cap_bound h hl)
    rcases h with h|h
    · exact h
    rcases d.covers m hb with hl|hh
    · exact il hc.1.2 hl h.2 ha.2.1
    exact ir hc.2 hh h.2 ha.2.2

structure Root where
  l : ℕ
  N : ℕ
  tree : Cover

def Root.box (g : Root) : Box := ⟨g.l,g.N,4,162,4,162⟩

def checkRoots (stop : ℕ) : ℕ → List Root → Bool
  | l, [] => decide (l = stop)
  | l, g::gs => decide (g.l = l ∧ l ≤ g.N ∧ g.N < stop) &&
    g.tree.check g.box 0 && checkRoots stop (g.N+1) gs

def Verified (gs : List Root) (n r s P C T : ℕ) :=
  ∀ g ∈ gs, g.l ≤ n → n ≤ g.N → g.tree.all (Ready n r s P C T)

theorem roots_sound {gs : List Root} {l stop : ℕ} (hc : checkRoots stop l gs)
    (hl : l ≤ n) (hn : n < stop) (ha : 4 ≤ r) (hr : r ≤ s) (hb : s ≤ 162)
    (hs : 400*s^2 < 729*n) (hv : Verified gs n r s P C T) : P+C ≤ T := by
  induction gs generalizing l with
  | nil =>
    simp only [checkRoots,decide_eq_true_eq] at hc
    omega
  | cons g gs ih =>
    simp only [checkRoots,Bool.and_eq_true,decide_eq_true_eq] at hc
    by_cases h : n ≤ g.N
    · have hi : g.box.inside n r s := ⟨by show g.l ≤ n; omega,h,ha,hr.trans hb,ha.trans hr,hb⟩
      exact Cover.sound hc.1.2 hi hr hs (.inl rfl) (hv g (by simp) hi.1 h)
    exact ih hc.2 (by omega) (fun z hz => hv z (List.mem_cons_of_mem _ hz))

end Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber
