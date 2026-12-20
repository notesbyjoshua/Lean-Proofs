import Nonstarred.Cutoff820.AllOrders.NormalizedData
import Nonstarred.Cutoff820.AllOrders.NormalizedColumns
import Nonstarred.Cutoff820.AllOrders.FiniteLow
import Nonstarred.Cutoff820.AllOrders.FiniteIntervals
import Nonstarred.Cutoff820.AllOrders.BridgeTests
import Nonstarred.Cutoff820.AllOrders.ScaledWindow

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized
open Finset
open scoped Classical

variable {n m a r s J : ℕ} {F E : Finset (Finset ℕ)} {i : Record}

noncomputable def ordinary (F : Finset (Finset ℕ)) := (longOrdinary F 4).card
noncomputable def crooked (F : Finset (Finset ℕ)) := (crookedMembers F).card
noncomputable def genuine (F : Finset (Finset ℕ)) :=
  ((nonunitRows F).filter fun A => 4 ≤ A.card).card

def supply (n u : ℕ) :=
  n.choose 3 - (n-1)^2/4 + ((u+1)^3 + 12*u*n + 3*n^2 + 2*n)/12

theorem supply_bound (hF : Admissible n F) (u : ℕ) :
    (∑ A ∈ crookedMembers F, (intrinsic A).card) + u*ordinary F ≤ supply n u := by
  have ho := occupied_estimate hF (show crookedMembers F ⊆ F from filter_subset _ _) u
  have hp : ordinary F ≤ (ordinaryRows F).card := card_le_card (filter_subset _ _)
  have ht := Nat.pow_le_pow_left (Nat.sub_le n 1) 2
  have hm := Nat.mul_le_mul_left u hp
  rw [mul_assoc 12 u] at ho
  unfold supply
  omega

noncomputable def actualLow (F E : Finset (Finset ℕ)) (j : ℕ) := scale*lowCount F E j

set_option maxHeartbeats 1200000 in
theorem family_inputs (hn : 820 ≤ n) (hF : Admissible n F)
    (hb : 7 ≤ m) (hu : m ≤ 162) (hJ : J ≤ 7) (t : Stage)
    (hf : t.fee = Fees.column m)
    (hpos : ∀ j, 1 ≤ j → j ≤ J → 0 < t.fee j)
    (hs : ∀ A ∈ crookedMembers F, A ∉ E → m ≤ A.card)
    (hx : scale*E.card ≤ t.X*n^2)
    (hk : scale*supply n i.u ≤ i.K*n^2)
    (hw : ∀ j, 1 ≤ j → j ≤ J →
      scale*(∑ A ∈ crookedMembers F, min j (deficit A)) ≤ t.W j*n^2)
    (hl : ∀ j, 1 ≤ j → j < J → actualLow F E j ≤ t.low j*n^2) :
    Inputs t i (n^2) (scale*ordinary F) (scale*crooked F) J (actualLow F E) := by
  have hd (A) (ha : A ∈ crookedMembers F) : 1 ≤ deficit A :=
    (fee_lower (mem_filter.mp ha).2 (le_refl 2) (row_min hF A (mem_filter.mp ha).1) J).1
  refine ⟨hpos,?_,?_,?_⟩
  · intro j hj hj'
    have ht : lowCount F E j ≤ crooked F :=
      (card_le_card (filter_subset _ _)).trans (card_le_card sdiff_subset)
    exact ⟨Nat.mul_le_mul_left _ ht,hl j hj hj'⟩
  · intro j hj hj'
    have h := clipped_count (crookedMembers F) E deficit (fun A => min j (deficit A))
      id (lowCount F E) 1 j _ E.card monotone_id le_rfl le_rfl
      (fun A ha _ => le_min hj (hd A ha))
      (fun A ha _ => ⟨hd A ha,by simp [min_comm]⟩) (fun _ _ => le_rfl)
    simp only [id_eq,Nat.add_sub_cancel_left,Nat.one_mul] at h
    have hm := Nat.mul_le_mul_left scale h
    rw [mul_add,mul_sum] at hm
    unfold actualLow crooked
    nlinarith only [hm,hw j hj hj',Nat.mul_le_mul_left (j-1) hx]
  · intro j hj hj'
    have hm : Monotone t.fee := hf.symm ▸ Fees.column_mono hb hu
    have h := clipped_count (crookedMembers F) E deficit (fun A => (intrinsic A).card)
      t.fee (lowCount F E) 0 j _ E.card hm le_rfl le_rfl
      (fun _ _ _ => Nat.zero_le _) (by
        intro A ha ho
        have hlen := card_le_card (on_board hF (Subset.refl (crookedMembers F)) A ha)
        rw [Nat.card_Icc,Nat.add_sub_cancel] at hlen
        obtain ⟨hd',hcost⟩ := full_price_row (by omega : 2 ≤ m) (hs A ha ho) hlen
          (mem_filter.mp ha).2 j
        rw [hf]
        exact ⟨hd',(Fees.table_price hn hb hu (le_min hd' hj)
          ((min_le_right _ _).trans (hj'.trans hJ))).trans hcost⟩) (fun _ _ => le_rfl)
    rw [Nat.sub_zero] at h
    have hv := Nat.mul_le_mul_left scale h
    rw [mul_add,mul_sum] at hv
    have ha := (Nat.mul_le_mul_left scale (supply_bound hF i.u)).trans hk
    unfold Stage.delta actualLow crooked
    simp_rw [← mul_assoc _ scale, mul_comm _ scale, mul_assoc scale]
    nlinarith only [hv,ha,Nat.mul_le_mul_left (t.fee j) hx]

/-- The common pair belongs to the original witnesses, even if the box
uses a smaller threshold. -/
theorem anchors (ha : 2 ≤ a) (har : a ≤ r)
    (hr : ∀ j < r, 1 < (shortCore n F j).card) :
    ∃ u v, 1 ≤ u ∧ u < v ∧ v ≤ n ∧ ∀ A ∈ F, A.card < a → u ∈ A ∧ v ∈ A := by
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp (hr (a-1) (by omega))
  obtain ⟨hx,h₁⟩ := mem_shortCore.mp hu
  obtain ⟨hy,h₂⟩ := mem_shortCore.mp hv
  rw [mem_Icc] at hx hy
  rcases lt_or_gt_of_ne huv with h|h
  · exact ⟨u,v,hx.1,h,hy.2,fun A hA hl => ⟨h₁ A hA (by omega),h₂ A hA (by omega)⟩⟩
  exact ⟨v,u,hy.1,h,hx.2,fun A hA hl => ⟨h₂ A hA (by omega),h₁ A hA (by omega)⟩⟩

theorem stock_bounds (hF : Admissible n F) (ha : 2 ≤ a) (har : a ≤ r)
    (hr : ∀ j < r, 1 < (shortCore n F j).card) :
    ordinary F ≤ stockValue n 4 ∧
    genuine F ≤ min (stepStock n 4) (stepStock n a + a.choose 3) ∧
    ∃ g ∈ Ico 1 n, genuine F ≤ stepStock n a + anchorStock a g := by
  obtain ⟨u,v,hu,huv,hv,hp⟩ := anchors ha har hr
  have he : genuine F ≤ (nonunitRows F).card := card_le_card (filter_subset _ _)
  refine ⟨?_,bridge_nonunit hF ha huv hp (filter_subset _ _) (fun _ h => (mem_filter.mp h).2),
    v-u,mem_Ico.mpr ⟨by omega,by omega⟩,he.trans (nonunit_direct hF ha huv hp)⟩
  rw [← stock_eval _ _ (by decide : 1 ≤ 4)]
  exact ordinary_stock hF (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)

theorem finish (hfew : (shortRows F).card ≤ 1)
    (h : scale*ordinary F + scale*crooked F + scale*genuine F ≤ scale*n.choose 2) :
    F.card ≤ n.choose 2 + 1 := by
  apply interval_upper (lo := n) (P := ordinary F) (G := genuine F)
    (qs := [(0,crooked F)]) le_rfl hfew le_rfl le_rfl
  · simp only [covers,Bool.and_eq_true,decide_eq_true_eq]
    unfold scale at h
    omega
  · intro q hq _
    rw [List.mem_singleton] at hq
    subst q
    exact le_rfl

/-- At length d the pair leaves at most d-1 offsets for the left endpoint.
The two endpoints of the anchor pair need not be consecutive. -/
theorem pair_loss {u v : ℕ} (huv : u < v)
    (hp : ∀ A ∈ F, A.card < m → u ∈ A ∧ v ∈ A) :
    ordinary F ≤ triangleSum (m-2)+(longOrdinary F m).card := by
  let S := (longOrdinary F 4).filter fun A => A.card < m
  have sub : longOrdinary F 4 ⊆ S ∪ longOrdinary F m := by
    intro A ha
    rcases lt_or_ge A.card m with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp ha).1,h⟩)
  have rep (A) : ∃ x y : ℕ, A ∈ S → A = Icc x y ∧ x ≤ u ∧ v ≤ y ∧
      A.card = y+1-x ∧ 4 ≤ A.card ∧ A.card < m := by
    by_cases ha : A ∈ S
    · obtain ⟨ha,hm⟩ := mem_filter.mp ha
      obtain ⟨ha,h₄⟩ := mem_filter.mp ha
      obtain ⟨ha,x,y,rfl⟩ := mem_filter.mp ha
      obtain ⟨h₁,h₂⟩ := hp _ ha hm
      exact ⟨x,y,fun _ => ⟨rfl,(mem_Icc.mp h₁).1,(mem_Icc.mp h₂).2,Nat.card_Icc x y,h₄,hm⟩⟩
    exact ⟨0,0,fun h => (ha h).elim⟩
  choose x y h using rep
  let T := (range (m-2)).sigma fun d => range (d+1)
  have he : S.card ≤ T.card := by
    apply card_le_card_of_injOn (fun A => ⟨A.card-2,u-x A⟩)
    · intro A ha
      have := h A ha
      exact mem_sigma.mpr ⟨mem_range.mpr (show A.card-2 < m-2 by omega),
        mem_range.mpr (show u-x A < A.card-2+1 by omega)⟩
    intro A ha B hb eq
    have ha' := h A ha
    have hb' := h B hb
    have hl : A.card-2 = B.card-2 := congrArg (fun z : Σ _ : ℕ, ℕ => z.1) eq
    have hr : u-x A = u-x B := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) eq
    exact ha'.1.trans ((congrArg₂ Icc (show x A = x B by omega)
      (show y A = y B by omega)).trans hb'.1.symm)
  have ht : T.card = triangleSum (m-2) := by
    simp only [T,card_sigma,card_range]
    generalize m-2 = d
    induction d with
    | zero => simp [triangleSum]
    | succ d ih => rw [sum_range_succ,ih,triangle_step]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (he.trans ht.le) _))

theorem stock_loss {v : ℕ} (hF : Admissible n F) (hn : n ≤ v) (hm : 4 ≤ m) :
    ordinary F ≤ stockValue v 4 - stockValue v m + (longOrdinary F m).card := by
  have h := length_transfer (enlarge_board hF hn) hm
  rw [stock_eval _ _ (by decide : 1 ≤ 4),stock_eval _ _ (by omega : 1 ≤ m)] at h
  unfold ordinary
  omega

def forced (p t loss : ℕ) := up (p*t^2) scale - loss

theorem forced_bound {p t loss : ℕ} (ht : t ≤ n) (hp : p*n^2 ≤ scale*ordinary F)
    (h : ordinary F ≤ loss+(longOrdinary F m).card) :
    forced p t loss ≤ (longOrdinary F m).card := by
  have hu := (up_spec (by decide : 0 < scale)).mpr
    ((Nat.mul_le_mul_left p (Nat.pow_le_pow_left ht 2)).trans hp)
  unfold forced
  omega

/-- One subrange of the board partition. The lower endpoint determines
the forced count, the upper endpoint is the board used for pitch packing. -/
theorem low_lift {p t loss v u cap : ℕ} (hF : Admissible n F) (ht : t ≤ n) (hv : n ≤ v)
    (hp : p*n^2 ≤ scale*ordinary F) (h : ordinary F ≤ loss+(longOrdinary F m).card)
    (hm : 2*u+2 ≤ m) (hs : ∀ A ∈ crookedMembers F, A ∉ E → m ≤ A.card)
    (N J : ℕ → ℕ)
    (hN : ∀ d ∈ Icc 1 ((v-1)/(m-u-1)),
      UnionTest v m (exteriorLength v m (m-u) d (cliqueWidth d u)) (forced p t loss) (N d))
    (hc : scale*(∑ d ∈ Icc 1 ((v-1)/(m-u-1)),
      pitchCharge v m (m-u) d u (forced p t loss) (N d) (J d)) ≤ cap*t^2) :
    actualLow F E u ≤ cap*n^2 := by
  have hl := finite_low (enlarge_board hF hv) hm hs (forced_bound ht hp h) N J hN
  exact (Nat.mul_le_mul_left scale hl).trans (hc.trans (Nat.mul_le_mul_left cap
    (Nat.pow_le_pow_left ht 2)))

theorem low_mono (F E : Finset (Finset ℕ)) : Monotone (lowCount F E) := by
  intro i j hij
  apply card_le_card
  intro A ha
  obtain ⟨ha,hd⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨ha,hd.trans hij⟩

theorem missing_stock {p loss Δ : ℕ} (hF : Admissible n F)
    (hp : p*n^2 ≤ scale*ordinary F) (hm : 1 ≤ m)
    (h : ordinary F ≤ loss+(longOrdinary F m).card)
    (hd : stockValue n m - forced p n loss ≤ Δ)
    (k : ℕ) (hk : m ≤ k) : stockValue n k ≤ (longOrdinary F k).card+Δ := by
  have hl := length_transfer hF hk
  rw [stock_eval _ _ hm,stock_eval _ _ (hm.trans hk)] at hl
  have := forced_bound le_rfl hp h
  omega

end Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized
