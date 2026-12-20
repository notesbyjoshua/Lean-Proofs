import Nonstarred.Cutoff820.AllOrders.NormalizedFamily
import Nonstarred.Cutoff820.AllOrders.NormalizedContacts
import Nonstarred.Cutoff820.AllOrders.NormalizedSupply
import Nonstarred.Cutoff820.AllOrders.FiberData
import Nonstarred.Cutoff820.AllOrders.FiberStock

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber
open Finset
open scoped Classical

variable {n m r s c J : ℕ} {K : Finset ℕ} {F E : Finset (Finset ℕ)}

theorem triple_eq (n u : ℕ) : tripleRaw n u = supply n u := by
  have he : (n^3+2*n-3*n^2)/6 = n.choose 3 := by
    have := choose3_eq n
    omega
  rw [tripleRaw,he,supply]

theorem exterior_union {l w b Δ : ℕ} (hF : Admissible n F) (hl : l ≤ n)
    (hm : 1 ≤ m) (hd : stockValue n (cutoff n m w) ≤
      (longOrdinary F (cutoff n m w)).card+Δ)
    (hb : stockValue (b-1) (cutoff l m w)+Δ < stockValue l (cutoff l m w)) :
    n - ((longOrdinary F (cutoff n m w)).biUnion id).card ≤ l-b := by
  let k := cutoff n m w
  let t := ((longOrdinary F k).biUnion id).card
  have hk : 1 ≤ k := hm.trans (le_max_left _ _)
  have hk' : 1 ≤ cutoff l m w := hm.trans (le_max_left _ _)
  have ht := ordinary_union_stock (S := longOrdinary F k) (L := k) hF
    (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
  have hu : (longOrdinary F k).biUnion id ⊆ Icc 1 n := by
    intro x hx
    obtain ⟨A,ha,hx⟩ := mem_biUnion.mp hx
    exact mem_Icc.mpr (hF.1.1.1 A (mem_filter.mp (mem_filter.mp ha).1).1 x hx)
  have hle : t ≤ n := by simpa [t,Nat.card_Icc] using card_le_card hu
  rw [← stock_eval _ _ hk] at hd
  rw [← stock_eval _ _ hk',← stock_eval _ _ hk'] at hb
  apply exterior_bound (a := n-t) (b := b) (Δ := Δ) (w := w) hl hm _ hb
  change lengthStock n k ≤ lengthStock (n-(n-t)) k + Δ
  rw [Nat.sub_sub_self hle]
  exact hd.trans (Nat.add_le_add_right ht _)

/-- All fields concern the same admissible family, thresholds and omitter. -/
structure Witness (n r s c : ℕ) (K : Finset ℕ) (F : Finset (Finset ℕ)) : Prop where
  lower : 820 ≤ n
  upper : n < 14400
  family : Admissible n F
  small : 400*s^2 < 729*n
  first : 6 < r
  order : r ≤ s
  atFirst : (shortCore n F r).card ≤ 1
  empty : shortCore n F s = ∅
  pair : ∀ j < r, 1 < (shortCore n F j).card
  center : c ∈ shortCore n F (s-1)
  omitter : ∃ W ∈ F, c ∉ W ∧ W.card = s
  few : (shortRows F).card ≤ 1
  bound : (crookedMembers F).card ≤ contactTotal contactBudget n r s
  positive : 0 < crooked F
  member : K ∈ F
  size : K.card ≤ r
  least : ∀ A ∈ F, K.card ≤ A.card
  costs : ∀ j v, ∑ A ∈ crookedMembers F, min j (deficit A) ≤ weightBudget n r s K.card j v

theorem witness (hn : 820 ≤ n) (hF : Admissible n F) (hbig : n.choose 2+1 < F.card) :
    ∃ r s c K, Witness n r s c K F := by
  have ht : n < 14400 := lt_of_not_ge fun h =>
    not_le_of_gt hbig (upper_scaled_window n h F hF)
  obtain ⟨r,s,c,W,K,h₆,hrs,hs,hr,hpair,he,hc,hw,ho,hsize,_,hfew,hb,hpos,_,_,hk,hl,hm,hcost,_⟩ :=
    small_columns hn hF hbig
  exact ⟨r,s,c,K,hn,ht,hF,hs,h₆,hrs,hr,he,hpair,hc,⟨W,hw,ho,hsize⟩,hfew,hb,
    by unfold crooked; omega,hk,hl,hm,hcost⟩

noncomputable def early (F : Finset (Finset ℕ)) (a : ℕ) :=
  (crookedMembers F).filter fun A => A.card < a

theorem Witness.common (h : Witness n r s c K F) (hm : 2 ≤ m) (hr : m ≤ r) :
    (early F m).card ≤ n ∧
    (∀ A ∈ crookedMembers F, A ∉ early F m → m ≤ A.card) ∧
    ordinary F ≤ triangleSum (m-2)+(longOrdinary F m).card := by
  obtain ⟨u,v,_,huv,_,hp⟩ := anchors hm hr h.pair
  have he : early F m ⊆ crookedMembers F := filter_subset _ _
  have hf : early F m ⊆ F := he.trans (filter_subset _ _)
  have ht := jain_pair h.family he huv.ne
    (fun A ha => hp A (hf ha) (mem_filter.mp ha).2) (on_board h.family he)
  rw [Nat.card_Icc,Nat.add_sub_cancel] at ht
  exact ⟨by omega,fun _ ha ho => le_of_not_gt fun e => ho (mem_filter.mpr ⟨ha,e⟩),
    pair_loss huv hp⟩

theorem Witness.rooted (h : Witness n r s c K F) {B : ℕ} (hm : m ≤ s)
    (hs : s ≤ B) (hb : B < n) :
    (rootedMembers (crookedMembers F) c).card ≤ contactBudget n B ∧
    (∀ A ∈ crookedMembers F, A ∉ rootedMembers (crookedMembers F) c → m ≤ A.card) := by
  obtain ⟨W,hw,ho,he⟩ := h.omitter
  have ht := rooted_contact h.family (mem_shortCore.mp h.center).1 hw ho
  rw [he] at ht
  refine ⟨enlarge_contacts ht hs hb,?_⟩
  intro A ha hA
  exact le_of_not_gt fun e => hA (mem_filter.mpr ⟨ha,
    (mem_shortCore.mp h.center).2 A (mem_filter.mp ha).1 (by omega)⟩)

set_option maxHeartbeats 900000 in
theorem family_valid (hn : 820 ≤ n) (hF : Admissible n F)
    (hb : 7 ≤ m) (hu : m ≤ 162) (hJ : J ≤ 7) (b : Band) (t : Stage)
    (hf : t.fee = Fees.column m)
    (hpos : ∀ j, 1 ≤ j → j ≤ J → 0 < t.fee j)
    (hs : ∀ A ∈ crookedMembers F, A ∉ E → m ≤ A.card)
    (hx : E.card ≤ t.X) (hk : tripleRaw n b.slope ≤ b.supply)
    (hw : ∀ j, 1 ≤ j → j ≤ J →
      (∑ A ∈ crookedMembers F, min j (deficit A)) ≤ t.W j)
    (hl : ∀ j, 1 ≤ j → j < J → lowCount F E j ≤ t.low j) :
    Valid b t (ordinary F) (crooked F) J (lowCount F E) := by
  have hd (A) (ha : A ∈ crookedMembers F) : 1 ≤ deficit A :=
    (fee_lower (mem_filter.mp ha).2 (le_refl 2) (row_min hF A (mem_filter.mp ha).1) J).1
  refine ⟨hpos,?_,?_,?_⟩
  · intro j hj hj'
    exact ⟨(card_le_card (filter_subset _ _)).trans (card_le_card sdiff_subset),hl j hj hj'⟩
  · intro j hj hj'
    have h := clipped_count (crookedMembers F) E deficit (fun A => min j (deficit A))
      id (lowCount F E) 1 j _ t.X monotone_id hx (hw j hj hj')
      (fun A ha _ => le_min hj (hd A ha))
      (fun A ha _ => ⟨hd A ha,by simp [min_comm]⟩) (fun _ _ => le_rfl)
    simpa only [id_eq,Nat.add_sub_cancel_left,Nat.one_mul,crooked] using h
  · intro j hj hj'
    have hm : Monotone t.fee := hf.symm ▸ Fees.column_mono hb hu
    have h := clipped_count (crookedMembers F) E deficit (fun A => (intrinsic A).card)
      t.fee (lowCount F E) 0 j _ t.X hm hx le_rfl
      (fun _ _ _ => Nat.zero_le _) (by
        intro A ha ho
        have hlen := card_le_card (on_board hF (Subset.refl (crookedMembers F)) A ha)
        rw [Nat.card_Icc,Nat.add_sub_cancel] at hlen
        obtain ⟨hd',hcost⟩ := full_price_row (by omega : 2 ≤ m) (hs A ha ho) hlen
          (mem_filter.mp ha).2 j
        rw [hf]
        exact ⟨hd',(Fees.table_price hn hb hu (le_min hd' hj)
          ((min_le_right _ _).trans (hj'.trans hJ))).trans hcost⟩) (fun _ _ => le_rfl)
    simp only [Nat.sub_zero] at h
    rw [triple_eq] at hk
    have := (supply_bound hF b.slope).trans hk
    unfold crooked Stage.delta
    linarith only [this,h]

/-- The residual obligations after the kernel-checked scalar header tests.
Neither obligation assumes a search heuristic or a unique winning column. -/
def Pending (n r s : ℕ) (F : Finset (Finset ℕ)) (b : Label) : Prop :=
  baseTest b.header → b.box.inside n r s →
    b.goal*n^2 ≤ scale*(n.choose 2-genuine F) ∧
    ∀ i ∈ b.intervals, i.check b.box i.p b.cap →
      left i.p n ≤ ordinary F → ordinary F ≤ right i.e n (fourStock n) →
        ordinary F + crooked F ≤ n.choose 2-genuine F

theorem Witness.ready (h : Witness n r s c K F) {b : Label}
    (hv : Pending n r s F b) :
    Ready n r s (ordinary F) (crooked F) (n.choose 2-genuine F) b := by
  intro ht hi
  obtain ⟨hgoal,hi'⟩ := hv ht hi
  simp only [baseTest,Label.header,decide_eq_true_eq] at ht
  have ho := (stock_bounds h.family (show 2 ≤ b.box.a by omega) hi.2.2.1 h.pair).1
  refine ⟨ho,hgoal,?_,hi'⟩
  exact (Nat.mul_le_mul_left scale h.bound).trans
    (first_bound ht.1 hi ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2.1)

theorem Cover.imp {t : Cover} {P Q : Label → Prop} (ht : t.all P)
    (hf : ∀ b, P b → Q b) : t.all Q := by
  induction t with
  | empty _ => trivial
  | leaf b => exact hf b ht
  | fork b _ _ _ _ il ir =>
    simp only [all] at *
    exact ⟨hf b ht.1,il ht.2.1,ir ht.2.2⟩

theorem obstruction (hn : 820 ≤ n) (hF : Admissible n F) (hbig : n.choose 2+1 < F.card) :
    ∃ r s c K, Witness n r s c K F ∧
      ∃ g ∈ (if n < 1000 then direct else wide), g.l ≤ n ∧ n ≤ g.N ∧
        ¬g.tree.all (Pending n r s F) := by
  obtain ⟨r,s,c,K,h⟩ := witness hn hF hbig
  refine ⟨r,s,c,K,h,?_⟩
  by_contra! he
  have h₆ := h.first
  have hv : Verified (if n < 1000 then direct else wide) n r s
      (ordinary F) (crooked F) (n.choose 2-genuine F) := by
    intro g hg hl hu
    exact Cover.imp (he g hg hl hu) (fun _ => h.ready)
  have hx := window hn h.upper (by omega : 4 ≤ r) h.order h.small hv
  have hp := h.positive
  exact not_le_of_gt hbig (finish h.few (by unfold scale; omega))

end Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber
open Finset
open scoped Classical
variable {n d c E : ℕ} {S : Finset (Finset ℕ)} {l r : Finset ℕ → ℕ}
variable {U : Finset ℕ}

def sharpLine (n E d : ℕ) :=
  if E = 0 then 0 else min (PitchPack.capacity n d) ((E+2*d-2)/d)

/-- Count sites on a residue line outside a union of pivot intervals.
The two sides can each lose at most d-1 sites in rounding. -/
theorem line_bound (h : IntervalFrame n c S l r) (hd : 0 < d)
    (hb : U ⊆ Icc 1 n) (hm : ∀ x ∈ U, ∀ y ∈ U, x ≡ y [MOD d])
    (ho : Disjoint U (S.biUnion id)) (he : n ≤ (S.biUnion id).card + E) :
    U.card ≤ sharpLine n E d := by
  let V := Icc 1 n \ S.biUnion id
  have mem (I) (hi : I ∈ S) (x) : x ∈ I ↔ l I ≤ x ∧ x ≤ r I :=
    (congrArg (fun J => x ∈ J) (h.rep I hi)).to_iff.trans mem_Icc
  have board : S.biUnion id ⊆ Icc 1 n := by
    intro x hx
    obtain ⟨I,hi,hx⟩ := mem_biUnion.mp hx
    have := (mem I hi _).mp hx
    have := h.ends I hi
    exact mem_Icc.mpr (by omega)
  have size : V.card ≤ E := by
    unfold V
    rw [card_sdiff board,Nat.card_Icc]
    omega
  have sub : U ⊆ V := fun _ hx => mem_sdiff.mpr ⟨hb hx,disjoint_left.mp ho hx⟩
  unfold sharpLine
  split
  · have := card_le_card sub
    omega
  refine le_min (PitchPack.residue_bound hb hm) ?_
  have piece (f : ℕ → Prop) [DecidablePred f]
      (hf : (∀ x, f x ↔ x ≤ c) ∨ (∀ x, f x ↔ ¬x ≤ c)) :
      (U.filter f).card*d+1 ≤ (V.filter f).card+d := by
    refine residue_piece hd (fun x hx y hy =>
      hm x (mem_filter.mp hx).1 y (mem_filter.mp hy).1) ?_
    intro x hx y hy z hz
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hz
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_Icc.mpr
      ⟨(mem_Icc.mp (hb hx)).1.trans h₁,h₂.trans (mem_Icc.mp (hb hy)).2⟩,?_⟩,?_⟩
    · intro hm'
      obtain ⟨I,hi,hz'⟩ := mem_biUnion.mp hm'
      have := (mem I hi z).mp hz'
      have := h.ends I hi
      rcases hf with hleft|hright
      · have := (hleft y).mp hy'
        exact disjoint_left.mp ho hy
          (mem_biUnion.mpr ⟨I,hi,(mem I hi y).mpr (by omega)⟩)
      · have := (hright x).mp hx'
        exact disjoint_left.mp ho hx
          (mem_biUnion.mpr ⟨I,hi,(mem I hi x).mpr (by omega)⟩)
    · rcases hf with hleft|hright
      · exact (hleft z).mpr (h₂.trans ((hleft y).mp hy'))
      · exact (hright z).mpr (fun hz => (hright x).mp hx' (h₁.trans hz))
  have left := piece (fun x => x ≤ c) (Or.inl (fun _ => Iff.rfl))
  have right := piece (fun x => ¬x ≤ c) (Or.inr (fun _ => Iff.rfl))
  have eu := congrArg (fun x => x*d) (filter_card_add_filter_neg_card_eq_card
    (s := U) (fun x => x ≤ c))
  simp only [Nat.add_mul] at eu
  have ev := filter_card_add_filter_neg_card_eq_card (s := V) (fun x => x ≤ c)
  apply (Nat.le_div_iff_mul_le hd).mpr
  omega

end Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber
open Finset

/-- Produce the unscaled W at the actual order, using a correction
proved for that board and thresholds chosen on the larger board. -/
theorem Witness.contact {n r s c l N A B j : ℕ} {K : Finset ℕ} {F : Finset (Finset ℕ)}
    (h : Witness n r s c K F) (hl : 820 ≤ l) (hn : l ≤ n) (hN : n ≤ N)
    (hr : r ≤ A) (hs : s ≤ B) (ha : A ≤ 162) (hb : B ≤ 162)
    (f v : ℕ → ℕ) (hf : PairPrice F (fun D => min j (deficit D)) f) :
    ∑ D ∈ crookedMembers F, min j (deficit D) ≤
      padded l A B (A-1) (fun t => gapPrice N f t (v t)) + (n-l)*(B+(A-1)*(A-1)) := by
  let z := fun t => if t = s then v B else v (A-1)
  have hne : r-1 ≠ s := by have := h.first; have := h.order; omega
  have hc := ordered_contacts h.family (corrected_price h.family hf z) h.atFirst h.empty
    (by omega) (by omega) h.member h.size
  rw [← padded_growth hl hn ha hb]
  refine hc.trans ?_
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n^2 from Nat.pow_pos (by omega))
  apply pad_lists (e := fun t => gapPrice n f t (z t)) (hl.trans hn) le_rfl hr hs ha hb
    (Nat.sub_le_sub_right (h.size.trans hr) 1) (by omega)
  · simp only [z,if_true]
    exact gap_lift hN hs _ (fun _ _ => le_rfl)
  · simp only [z,if_neg hne]
    exact gap_lift hN (Nat.sub_le_sub_right hr 1) _ (fun _ _ => le_rfl)

end Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber
