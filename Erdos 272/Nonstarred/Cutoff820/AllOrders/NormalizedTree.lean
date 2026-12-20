import Mathlib.Tactic.Linarith

/-! Closed normalized price intervals. All actual prices are numerators
over the same positive denominator D. No floor is taken at an interval
boundary. The numerical checker here verifies the subdivision and the
terminal comparisons. Its separate semantic obligations are in Supports. -/
namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized

def scale : ℕ := 1000000000

structure Record where
  p : ℕ
  e : ℕ
  divisor : ℕ
  stage : ℕ
  j : ℕ
  f : ℕ
  z : ℕ
  u : ℕ
  K : ℕ

def Record.test (i : Record) (H : ℕ) : Bool :=
  if i.f = 0 then decide (i.z + i.e ≤ H)
  else decide (i.K+i.z+i.f*i.p ≤ i.f*H+i.u*i.p ∧
    i.K+i.z+i.f*i.e ≤ i.f*H+i.u*i.e)

def Record.support (i : Record) (D x y : ℕ) : Prop :=
  i.p*D ≤ x → if i.f = 0 then y ≤ i.z*D else i.f*y+i.u*x ≤ (i.K+i.z)*D

variable {D x y H p e f u z : ℕ}

theorem affine (hf : 0 < f) (hl : p*D ≤ x) (hr : x ≤ e*D)
    (hy : f*y+u*x ≤ z*D)
    (hp : z+f*p ≤ f*H+u*p) (he : z+f*e ≤ f*H+u*e) :
    x+y ≤ H*D := by
  apply Nat.le_of_mul_le_mul_left _ hf
  rcases le_total f u with h | h
  · have ht := Nat.mul_le_mul h (le_refl (x-p*D))
    have ha := Nat.sub_add_cancel hl
    nlinarith only [Nat.mul_le_mul_right D hp,hy,ht,
      congrArg (fun t => f*t) ha, congrArg (fun t => u*t) ha]
  · have ht := Nat.mul_le_mul h (le_refl (e*D-x))
    have ha := Nat.sub_add_cancel hr
    nlinarith only [Nat.mul_le_mul_right D he,hy,ht,
      congrArg (fun t => f*t) ha, congrArg (fun t => u*t) ha]

theorem Record.sound (i : Record) (ht : i.test H) (hs : i.support D x y)
    (hl : i.p*D ≤ x) (hr : x ≤ i.e*D) : x+y ≤ H*D := by
  specialize hs hl
  unfold test at ht
  by_cases hf : i.f = 0
  · simp only [hf,if_true,decide_eq_true_eq] at ht hs
    nlinarith only [hr,hs,Nat.mul_le_mul_right D ht]
  · simp only [hf,if_false,decide_eq_true_eq] at ht hs
    exact affine (Nat.pos_of_ne_zero hf) hl hr hs ht.1 ht.2

structure Box where
  l : ℕ
  N : ℕ
  a : ℕ
  A : ℕ
  b : ℕ
  B : ℕ
  deriving DecidableEq

def Box.inside (q : Box) (n r s : ℕ) : Prop :=
  q.l ≤ n ∧ n ≤ q.N ∧ q.a ≤ r ∧ r ≤ q.A ∧ q.b ≤ s ∧ s ≤ q.B

def Box.clip (q : Box) (h : ℕ) : Box :=
  { q with A := min q.A h, b := max q.b q.a, B := h }

/-- h witnesses the capped integer square root. -/
def Box.height (q : Box) (h : ℕ) : Bool :=
  decide (h ≤ q.B ∧ 400*h^2 < 729*q.N ∧ (h = q.B ∨ 729*q.N ≤ 400*(h+1)^2))

variable {q : Box} {n r s h : ℕ}
theorem Box.clipped (hi : q.inside n r s) (hr : r ≤ s) (hs : 400*s^2 < 729*n)
    (hc : q.height h) : (q.clip h).inside n r s := by
  simp only [height,decide_eq_true_eq] at hc
  unfold inside at hi
  have h' : s ≤ h := by
    by_contra! he
    have := Nat.pow_le_pow_left (show h+1 ≤ s from he) 2
    omega
  exact ⟨hi.1,hi.2.1,hi.2.2.1,le_min hi.2.2.2.1 (hr.trans h'),
    max_le hi.2.2.2.2.1 (hi.2.2.1.trans hr),h'⟩

inductive Axis | board | first | second

def Axis.valid (d : Axis) (q : Box) (m : ℕ) : Bool :=
  match d with
  | .board => decide (q.l ≤ m ∧ m < q.N)
  | .first => decide (q.a ≤ m ∧ m < q.A)
  | .second => decide (q.N < 1000 ∧ q.b ≤ m ∧ m < q.B)

def Axis.left (d : Axis) (q : Box) (m : ℕ) : Box :=
  match d with
  | .board => {q with N := m}
  | .first => {q with A := m}
  | .second => {q with B := m}

def Axis.right (d : Axis) (q : Box) (m : ℕ) : Box :=
  match d with
  | .board => {q with l := m+1}
  | .first => {q with a := m+1}
  | .second => {q with b := m+1}

theorem Axis.covers (d : Axis) (m : ℕ) (hi : q.inside n r s) :
    (d.left q m).inside n r s ∨ (d.right q m).inside n r s := by
  cases d <;> simp only [Box.inside,left,right] at * <;> omega

structure Node where
  box : Box
  start : ℕ
  cap : ℕ
  goal : ℕ
  W : ℕ
  records : List Record
  stop : ℕ

def Node.checkList (b : Node) : ℕ → List Record → Bool
  | p, [] => decide (p = b.stop)
  | p, i::is =>
    decide (p = i.p ∧ p < i.e ∧ i.e ≤ b.cap ∧ 7 ≤ b.box.a ∧
      0 < i.divisor ∧ i.divisor ≤ 12 ∧ i.stage ≤ (if b.box.N < 1000 then 1 else 0) ∧
      1 ≤ i.j ∧ i.j ≤ (if b.box.N < 1000 then 7 else 5) ∧ i.u ≤ 2*b.box.N) &&
    i.test b.goal && b.checkList i.e is

def Node.check (b : Node) (q : Box) (p : ℕ) : Bool :=
  q.height b.box.B && decide (q.clip b.box.B = b.box ∧ p = b.start ∧ 0 < b.cap) &&
  b.checkList (max p (b.goal-b.W)) b.records

/-- T is the remaining budget for ordinary and crooked rows combined. -/
structure Supports (b : Node) (D x y T : ℕ) : Prop where
  budget : b.goal*D ≤ T
  stock : x ≤ b.cap*D
  prefixBound : y ≤ b.W*D
  rows : ∀ i ∈ b.records, i.support D x y

def suffix (p D x : ℕ) := p = 0 ∨ p*D < x

theorem list_sound {b : Node} {is : List Record}
    (hc : b.checkList p is) (ha : ∀ i ∈ is, i.support D x y) (hp : suffix p D x) :
    x+y ≤ b.goal*D ∨ suffix b.stop D x := by
  induction is generalizing p with
  | nil =>
    simp only [Node.checkList,decide_eq_true_eq] at hc
    exact .inr (hc ▸ hp)
  | cons i is ih =>
    simp only [Node.checkList,Bool.and_eq_true,decide_eq_true_eq] at hc
    by_cases h : x ≤ i.e*D
    · apply Or.inl
      apply i.sound hc.1.2 (ha i (by simp)) _ h
      rw [← hc.1.1.1]
      rcases hp with rfl | hp
      · simp
      exact hp.le
    exact ih hc.2 (fun j hj => ha j (List.mem_cons_of_mem _ hj)) (.inr (by omega))

variable {T : ℕ}
theorem node_sound {b : Node} (hc : b.check q p) (hi : q.inside n r s)
    (hr : r ≤ s) (hs : 400*s^2 < 729*n) (hp : suffix p D x)
    (ha : b.box.inside n r s → Supports b D x y T) :
    b.box.inside n r s ∧ (x+y ≤ T ∨ (b.stop < b.cap ∧ suffix b.stop D x)) := by
  simp only [Node.check,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hb := Box.clipped hi hr hs hc.1.1
  rw [hc.1.2.1] at hb
  specialize ha hb
  refine ⟨hb,?_⟩
  by_cases he : b.W ≤ b.goal ∧ x ≤ (b.goal-b.W)*D
  · apply Or.inl
    apply le_trans _ ha.budget
    have ht := Nat.add_le_add he.2 ha.prefixBound
    rwa [← Nat.add_mul,Nat.sub_add_cancel he.1] at ht
  have hm : suffix (max p (b.goal-b.W)) D x := by
    rcases le_total (b.goal-b.W) p with h|h
    · rwa [max_eq_left h]
    rw [max_eq_right h]
    unfold suffix
    omega
  rcases list_sound hc.2 ha.rows hm with h|h
  · exact .inl (h.trans ha.budget)
  refine .inr ⟨?_,h⟩
  by_contra! hge
  have := ha.stock.trans (Nat.mul_le_mul_right D hge)
  unfold suffix at h
  omega


inductive Tree where
  | empty (height : ℕ)
  | leaf (node : Node)
  | fork (node : Node) (axis : Axis) (mid : ℕ) (lo hi : Tree)

def Tree.check : Tree → Box → ℕ → Bool
  | .empty h, q, _ => q.height h &&
      decide ((q.clip h).A < q.a ∨ h < (q.clip h).b)
  | .leaf b, q, p => b.check q p && decide (b.cap ≤ b.stop)
  | .fork b d m lo hi, q, p =>
      b.check q p && decide (b.stop < b.cap) && d.valid b.box m &&
      lo.check (d.left b.box m) b.stop && hi.check (d.right b.box m) b.stop

def Tree.all (P : Node → Prop) : Tree → Prop
  | .empty _ => True
  | .leaf b => P b
  | .fork b _ _ lo hi => P b ∧ lo.all P ∧ hi.all P

def atPoint (n r s D x y T : ℕ) (b : Node) : Prop :=
  b.box.inside n r s → Supports b D x y T

theorem Tree.sound {t : Tree} (hc : t.check q p) (hi : q.inside n r s)
    (hr : r ≤ s) (hs : 400*s^2 < 729*n) (hp : suffix p D x)
    (ha : t.all (atPoint n r s D x y T)) : x+y ≤ T := by
  induction t generalizing q p with
  | empty h =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
    have ht := Box.clipped hi hr hs hc.1
    simp only [Box.inside,Box.clip] at ht hc
    omega
  | leaf b =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
    have := (node_sound hc.1 hi hr hs hp ha).2
    omega
  | fork b d m lo hi' il ir =>
    simp only [check,Bool.and_eq_true] at hc
    change atPoint _ _ _ _ _ _ _ b ∧ _ at ha
    obtain ⟨hb,h⟩ := node_sound hc.1.1.1.1 hi hr hs hp ha.1
    rcases h with h|h
    · exact h
    rcases d.covers m hb with hl|hh
    · exact il hc.1.2 hl h.2 ha.2.1
    exact ir hc.2 hh h.2 ha.2.2

structure Group where
  l : ℕ
  N : ℕ
  tree : Tree

def Group.root (g : Group) : Box := ⟨g.l,g.N,4,162,4,162⟩

def forestCheck (stop : ℕ) : ℕ → List Group → Bool
  | l, [] => decide (l = stop)
  | l, g::gs => decide (g.l = l ∧ l ≤ g.N ∧ g.N < stop) &&
    g.tree.check g.root 0 && forestCheck stop (g.N+1) gs

def Supported (gs : List Group) (n r s D x y T : ℕ) :=
  ∀ g ∈ gs, g.l ≤ n → n ≤ g.N → g.tree.all (atPoint n r s D x y T)

theorem forest_sound {gs : List Group} {l stop : ℕ} (hc : forestCheck stop l gs)
    (hl : l ≤ n) (hn : n < stop) (ha : 4 ≤ r) (hr : r ≤ s) (hb : s ≤ 162)
    (hs : 400*s^2 < 729*n) (hv : Supported gs n r s D x y T) : x+y ≤ T := by
  induction gs generalizing l with
  | nil =>
    simp only [forestCheck,decide_eq_true_eq] at hc
    omega
  | cons g gs ih =>
    simp only [forestCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
    by_cases h : n ≤ g.N
    · have hi : g.root.inside n r s := ⟨by show g.l ≤ n; omega,h,ha,hr.trans hb,ha.trans hr,hb⟩
      exact Tree.sound hc.1.2 hi hr hs (.inl rfl) (hv g (by simp) hi.1 h)
    exact ih hc.2 (by omega) (fun z hz => hv z (List.mem_cons_of_mem _ hz))

end Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized
