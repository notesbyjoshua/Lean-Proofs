import Nonstarred.Cutoff820.AllOrders.FiberFamily
import Nonstarred.Cutoff820.AllOrders.FiberCorrection
import Nonstarred.Cutoff820.AllOrders.FiberBudget

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber
open Finset
open scoped Classical

variable {n r s c a : ℕ} {K : Finset ℕ} {F E : Finset (Finset ℕ)}
variable {q : Box} {t : Table} {i : Interval}

theorem nonunit_stock (n a : ℕ) (ha : 1 ≤ a) : nonunit n a = stepStock n a := by
  rw [nonunit_eq,stepStock]
  apply sum_congr rfl
  intro d _
  rw [stock_eval _ _ ha]
  rfl

theorem anchor_stock (a g : ℕ) (ha : 3 ≤ a) :
    gapSum a g (a-2) = anchorStock a g := by
  rw [gap_sum,anchorStock]
  apply sum_congr rfl
  intro d hd
  exact (anchor_term a d ha (mem_Icc.mp (mem_filter.mp hd).1).1).symm

theorem Witness.allowance_bound (h : Witness n r s c K F) (ha : 4 ≤ a) (hr : a ≤ r) :
    genuine F ≤ allowance n a := by
  obtain ⟨_,hw,g,hg,hd⟩ := stock_bounds h.family (by omega : 2 ≤ a) hr h.pair
  rw [allowance,nonunit_stock n a (by omega),nonunit_stock n 4 (by decide)]
  split
  · apply hd.trans
    rw [← anchor_stock _ _ (by omega : 3 ≤ a)]
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hg
    exact Nat.add_le_add_left (max_gap _ _ _ h₁ (by omega)) _
  have he : choose3 a = a.choose 3 := by
    have := choose3_eq a
    unfold choose3
    omega
  rwa [he]

theorem Witness.header (h : Witness n r s c K F) {b : Label} (hi : b.box.inside n r s)
    (ha : 4 ≤ b.box.a) (hc : headerRange b) :
    b.goal*n^2 ≤ scale*(n.choose 2-genuine F) := by
  unfold headerRange at hc
  have h₁ := every_sound hc hi.1 (by have := hi.2.1; omega)
  simp only [headerOK,decide_eq_true_eq,choose2] at h₁
  rw [Nat.choose_two_right]
  exact h₁.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left
    (h.allowance_bound ha hi.2.2.1) _))

def lowerSize (q : Box) (a : ℕ) := if a = 0 then q.a else q.b

noncomputable def exceptions (F : Finset (Finset ℕ)) (c : ℕ) (q : Box) (a : ℕ) :=
  if a = 0 then early F q.a else rootedMembers (crookedMembers F) c

def WeightOK (q : Box) (t : Table) (j : ℕ) :=
  if j = 1 then firstWeight q ≤ t.weights 1 else
  ∃ v : ℕ → ℕ, padded q.l q.A q.B (q.A-1)
    (fun k => gapPrice q.N (fiberCorrection q.N j) k (v k)) ≤ t.weights j

theorem Witness.weight (h : Witness n r s c K F) (hi : q.inside n r s)
    (hl : 820 ≤ q.l) (ha : q.A ≤ 162) (hb : q.B ≤ 162)
    {j : ℕ} (hw : WeightOK q t j) :
    (∑ D ∈ crookedMembers F, min j (deficit D)) ≤ t.weight q n j := by
  obtain ⟨hn,hN,_,hr,_,hs⟩ := hi
  unfold WeightOK at hw
  unfold Table.weight
  split at hw
  · next hj =>
    subst j
    have ht := sum_le_sum (s := crookedMembers F) (fun D _ => min_le_left 1 (deficit D))
    rw [sum_const,smul_eq_mul,mul_one] at ht
    apply (ht.trans h.bound).trans
    apply le_trans _ (Nat.add_le_add_right hw _)
    rw [first_eq,← padded_growth hl hn ha hb]
    apply Nat.le_of_mul_le_mul_right _ (show 0 < n^2 from Nat.pow_pos (by omega))
    simpa only [padded,add_zero,contactSum,contactTotal] using
      pad_lists (e := fun _ => 0) (E := fun _ => 0) (hl.trans hn) le_rfl hr hs ha hb
        (Nat.sub_le_sub_right hr 1) (by omega) le_rfl le_rfl
  obtain ⟨v,hv⟩ := hw
  exact (h.contact hl hn hN hr hs ha hb _ v (fiber_pairs h.family hN j)).trans
    (Nat.add_le_add_right hv _)

structure StageOK (q : Box) (i : Interval) (t : Table) (F : Finset (Finset ℕ))
    (c a : ℕ) : Prop where
  fees : t.fees (lowerSize q a) = Fees.column (lowerSize q a)
  pos : ∀ j, 1 ≤ j → j ≤ i.last q a → 0 < t.fees (lowerSize q a) j
  weights : ∀ j, 1 ≤ j → j ≤ i.last q a → WeightOK q t j
  selected : ∀ j, 1 ≤ j → j < i.last q a → i.pick a j →
    lowCount F (exceptions F c q a) j ≤ t.low a j

theorem Witness.stage (h : Witness n r s c K F) (hi : q.inside n r s)
    (hl : 820 ≤ q.l) (ha : q.A ≤ 162) (hb : q.B ≤ 162)
    (hm : 7 ≤ lowerSize q a) (hj : i.last q a ≤ 7)
    (hy : crooked F ≤ t.weight q n 1) (hv : StageOK q i t F c a) :
    Valid (i.band n q.a) (t.stage q i n a) (ordinary F) (crooked F)
      (i.last q a) (lowCount F (exceptions F c q a)) := by
  have hu : lowerSize q a ≤ 162 := by unfold Box.inside at hi; unfold lowerSize; split <;> omega
  have he : (exceptions F c q a).card ≤ (t.stage q i n a).X ∧
      ∀ D ∈ crookedMembers F, D ∉ exceptions F c q a → lowerSize q a ≤ D.card := by
    by_cases hz : a = 0
    · simp only [lowerSize,hz,if_true,exceptions,Table.stage] at hm ⊢
      have hp := h.common (by omega : 2 ≤ q.a) hi.2.2.1
      exact ⟨hp.1,hp.2.1⟩
    simp only [lowerSize,if_neg hz,exceptions,Table.stage]
    have hr := h.rooted hi.2.2.2.2.1 hi.2.2.2.2.2 (by have := h.lower; omega)
    simpa only [contactBudget,slot,Nat.choose_two_right] using hr
  refine family_valid h.lower h.family hm hu hj _ _ hv.fees hv.pos he.2 he.1 le_rfl
    (fun j h₁ h₂ => h.weight hi hl ha hb (hv.weights j h₁ h₂)) ?_
  intro j h₁ h₂
  apply cap_sound (low_mono _ _) _ hv.selected h₁ h₂
  intro k
  exact ((card_le_card (filter_subset _ _)).trans (card_le_card sdiff_subset)).trans hy

/-- Only orders with a nonempty price fiber need the geometric and
scalar certificates. Both stages concern the original admissible family. -/
def Certificate (n c : ℕ) (F : Finset (Finset ℕ)) (b : Label) : Prop :=
  headerRange b ∧ ∀ i ∈ b.intervals, i.check b.box i.p b.cap →
    left i.p n ≤ ordinary F → ordinary F ≤ right i.e n (fourStock n) →
    ∃ t, WeightOK b.box t 1 ∧ StageOK b.box i t F c 0 ∧
      (i.stage = 1 → 7 ≤ b.box.b ∧ StageOK b.box i t F c 1) ∧ passes b.box i t

theorem Witness.pending (h : Witness n r s c K F) {b : Label}
    (hc : Certificate n c F b) : Pending n r s F b := by
  intro ht hi
  simp only [baseTest,Label.header,decide_eq_true_eq] at ht
  obtain ⟨hl,hm,hA,hB,_⟩ := ht
  refine ⟨h.header hi hm hc.1,?_⟩
  intro i hmem htest hp hb
  obtain ⟨t,hw,h₀,h₁,hpass⟩ := hc.2 i hmem htest hp hb
  simp only [Interval.check,decide_eq_true_eq] at htest
  have hy : crooked F ≤ t.weight b.box n 1 := by
    have hw' := h.weight hi hl hA hB hw
    have he : ∑ D ∈ crookedMembers F, min 1 (deficit D) = crooked F := by
      have he' (D) (hD : D ∈ crookedMembers F) : min 1 (deficit D) = 1 :=
        min_eq_left (fee_lower (mem_filter.mp hD).2 (le_refl 2)
          (row_min h.family D (mem_filter.mp hD).1) 1).1
      rw [sum_congr rfl (g := fun _ => 1) he',sum_const,smul_eq_mul,mul_one]
      rfl
    rw [he] at hw'
    exact hw'
  have hj : i.j ≤ 7 := htest.2.2.2.2.2.2.1
  have ha : 7 ≤ b.box.a := htest.2.2.2.1
  have hj₀ : i.last b.box 0 ≤ 7 := by unfold Interval.last; split <;> omega
  have he := h.stage hi hl hA hB (show 7 ≤ lowerSize b.box 0 from ha) hj₀ hy h₀
  have hs (hz : i.stage = 1) :
      Valid (i.band n b.box.a) (t.stage b.box i n 1) (ordinary F) (crooked F)
        i.j (lowCount F (exceptions F c b.box 1)) := by
    have hlast : i.last b.box 1 = i.j := by simp [Interval.last,hz]
    obtain ⟨hs',hsecond⟩ := h₁ hz
    have hj₁ : i.last b.box 1 ≤ 7 := hlast.le.trans hj
    have hv := h.stage hi hl hA hB (show 7 ≤ lowerSize b.box 1 from hs') hj₁ hy hsecond
    rwa [hlast] at hv
  have hu := passes_sound hpass hi hp hb hy he hs
  rw [Nat.choose_two_right]
  exact hu.trans (Nat.sub_le_sub_left (h.allowance_bound hm hi.2.2.1) _)

theorem certificate_obstruction (hn : 820 ≤ n) (hF : Admissible n F)
    (hbig : n.choose 2+1 < F.card) :
    ∃ r s c K, Witness n r s c K F ∧
      ∃ g ∈ (if n < 1000 then direct else wide), g.l ≤ n ∧ n ≤ g.N ∧
        ¬g.tree.all (fun b => b.box.inside n r s → Certificate n c F b) := by
  obtain ⟨r,s,c,K,h,g,hg,hl,hu,hnot⟩ := obstruction hn hF hbig
  exact ⟨r,s,c,K,h,g,hg,hl,hu,fun hv =>
    hnot (Cover.imp hv (fun _ hcert ht hi => h.pending (hcert hi) ht hi))⟩

end Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber
