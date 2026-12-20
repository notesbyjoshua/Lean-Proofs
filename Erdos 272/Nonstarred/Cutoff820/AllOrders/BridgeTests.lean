import Nonstarred.Cutoff820.AllOrders.BridgeSpan
import Nonstarred.Cutoff820.AllOrders.SmallWindow

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical
variable {n r s k b j e c : ℕ} {F E : Finset (Finset ℕ)} {K W : Finset ℕ}

def columnCorrection (n j : ℕ) :=
  if n ≤ 999 then spanCorrection 998 j else bridgeCorrection j

theorem column_pairs (hF : Admissible n F) (j : ℕ) :
    PairPrice F (fun A => min j (deficit A)) (columnCorrection n j) := by
  unfold columnCorrection
  split
  · exact span_pairs hF (by omega) j
  · exact bridge_all hF j

/-- Use the uncorrected Jain bound in the first column. Higher columns
allow an arbitrary threshold for each list length. -/
def weightBudget (n r s k j : ℕ) (v : ℕ → ℕ) :=
  let p := if j = 1 then contactBudget else correctedBudget n (columnCorrection n j) v
  p n s + contactSum p (n-1) (r-1) (k-1)

theorem weight_bound (hF : Admissible n F)
    (hr : (shortCore n F r).card ≤ 1) (he : shortCore n F s = ∅)
    (hs : s < n) (hn : 2*r ≤ n) (hk : K ∈ F) (hl : K.card ≤ r) (j : ℕ) (v : ℕ → ℕ) :
    ∑ A ∈ crookedMembers F, min j (deficit A) ≤ weightBudget n r s K.card j v := by
  by_cases hj : j = 1
  · subst j
    have hu := sum_le_sum (s := crookedMembers F) (fun A _ => min_le_left 1 (deficit A))
    rw [sum_const,smul_eq_mul,mul_one] at hu
    exact hu.trans (first_weight hF hr he hs hn hk hl)
  · simp only [weightBudget,if_neg hj]
    exact ordered_contacts hF (corrected_price hF (column_pairs hF j) v) hr he hs hn hk hl

/-- The two numerical updates, including the cap by an earlier upper
bound on C. There is no restriction relating the price column to b. -/
def Column (F E : Finset (Finset ℕ)) (n r s k b e : ℕ) :=
  ∀ (j : ℕ) (v p L : ℕ → ℕ) (C : ℕ), 1 ≤ j → Monotone p →
    (∀ i, 1 ≤ i → i ≤ j → p i ≤ fullTable n b i) →
    (∀ i ∈ Ico 1 j, lowCount F E i ≤ L i) → (crookedMembers F).card ≤ C →
    j * (crookedMembers F).card ≤ weightBudget n r s k j v + (j-1)*e +
      ∑ i ∈ Ico 1 j, min C (L i) ∧
    p j * (crookedMembers F).card ≤
      n.choose 3 - ((occupied n F).card + (n-1)^2/4) + p j*e +
        ∑ i ∈ Ico 1 j, (p (i+1)-p i)*min C (L i)

theorem column_bound (hF : Admissible n F)
    (hw : ∀ (j : ℕ) (v : ℕ → ℕ),
      ∑ A ∈ crookedMembers F, min j (deficit A) ≤ weightBudget n r s k j v)
    (hb : 2 ≤ b) (he : E.card ≤ e) (hs : ∀ A ∈ crookedMembers F, A ∉ E → b ≤ A.card) :
    Column F E n r s k b e := by
  intro j v p L C hj hp hprice hL hC
  have hlow (i) (hi : i ∈ Ico 1 j) : lowCount F E i ≤ min C (L i) :=
    le_min (((card_le_card (filter_subset _ _)).trans (card_le_card sdiff_subset)).trans hC) (hL i hi)
  have hd (A) (ha : A ∈ crookedMembers F) : 1 ≤ deficit A :=
    (fee_lower (mem_filter.mp ha).2 (le_refl 2) (row_min hF A (mem_filter.mp ha).1) j).1
  constructor
  · have ht := clipped_count (crookedMembers F) E deficit (fun A => min j (deficit A))
      id (fun i => min C (L i)) 1 j _ e monotone_id he (hw j v)
      (fun A ha _ => le_min hj (hd A ha)) (fun A ha _ => ⟨hd A ha,by simp [min_comm]⟩) hlow
    simpa using ht
  · have ht := family_stock hF (show crookedMembers F ⊆ F from filter_subset _ _)
    refine clipped_count (crookedMembers F) E deficit (fun A => (intrinsic A).card)
      p (fun i => min C (L i)) 0 j _ e hp he
      (by change (∑ A ∈ crookedMembers F, (intrinsic A).card) ≤ _; omega)
      (fun _ _ _ => Nat.zero_le _) ?_ hlow
    intro A ha ho
    have hn := card_le_card (on_board hF (Subset.refl (crookedMembers F)) A ha)
    rw [Nat.card_Icc,Nat.add_sub_cancel] at hn
    obtain ⟨hd',hcost⟩ := full_price_row hb (hs A ha ho) hn (mem_filter.mp ha).2 j
    exact ⟨hd',(hprice _ (le_min hd' hj) (min_le_right _ _)).trans hcost⟩

theorem small_columns (hn : 820 ≤ n) (hF : Admissible n F) (hbig : n.choose 2+1 < F.card) :
    ∃ r s c W K, 6 < r ∧ r ≤ s ∧ 400*s^2 < 729*n ∧
      (shortCore n F r).card ≤ 1 ∧ (∀ i < r, 1 < (shortCore n F i).card) ∧
      shortCore n F s = ∅ ∧ c ∈ shortCore n F (s-1) ∧
      W ∈ F ∧ c ∉ W ∧ W.card = s ∧ (∀ A ∈ F, 3 ≤ A.card) ∧
      (shortRows F).card ≤ 1 ∧
      (crookedMembers F).card ≤ contactTotal contactBudget n r s ∧
      81*n^2 < 1000*(crookedMembers F).card ∧
      33*n < 1000*(r-1)^2 ∧ (14400 ≤ n → n < 16*(r-1)^2) ∧
      K ∈ F ∧ K.card ≤ r ∧ (∀ A ∈ F, K.card ≤ A.card) ∧
      (∀ j v, ∑ A ∈ crookedMembers F, min j (deficit A) ≤ weightBudget n r s K.card j v) ∧
      Column F ((crookedMembers F).filter fun A => A.card < r) n r s K.card r
        (if K.card < r then n-2 else 0) ∧
      Column F (rootedMembers (crookedMembers F) c) n r s K.card s (contactBudget n s) := by
  obtain ⟨r,s,c,W,h6,hrs,hs,hr,hfirst,he,hc,hw,ho,hsize,hmin,hfew,_,_,hb,ht,_,hl,_,hlarge⟩ :=
    small_obstruction hn hF hbig
  have hK : ∃ K ∈ F, K.card ≤ r := by
    by_contra! h
    have hsub : Icc 1 n ⊆ shortCore n F r := by
      intro t ht
      exact mem_shortCore.mpr ⟨ht,fun A ha hl => (not_le_of_gt (h A ha) hl).elim⟩
    have := (card_le_card hsub).trans hr
    rw [Nat.card_Icc,Nat.add_sub_cancel] at this
    omega
  obtain ⟨D,hd,hd'⟩ := hK
  obtain ⟨K,hk,hminK⟩ := exists_min_image F Finset.card ⟨D,hd⟩
  have hk' := (hminK D hd).trans hd'
  have := small_ratio hn hs
  have hW := weight_bound hF hr he (by omega) (by omega) hk hk'
  refine ⟨r,s,c,W,K,h6,hrs,hs,hr,hfirst,he,hc,hw,ho,hsize,hmin,hfew,hb,ht,hl,
    fun h => (hlarge h).1,hk,hk',hminK,hW,?_,?_⟩
  · obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (hfirst (r-1) (by omega))
    let E := (crookedMembers F).filter fun A => A.card < r
    have sub : E ⊆ crookedMembers F := filter_subset _ _
    have hf : E ⊆ F := sub.trans (filter_subset _ _)
    have pair (A) (ha : A ∈ E) : x ∈ A ∧ y ∈ A := by
      have hl : A.card < r := (mem_filter.mp ha).2
      exact ⟨(mem_shortCore.mp hx).2 A (hf ha) (by omega),
        (mem_shortCore.mp hy).2 A (hf ha) (by omega)⟩
    have hh := jain_pair hF sub hxy pair (on_board hF sub)
    rw [Nat.card_Icc,Nat.add_sub_cancel] at hh
    have hcard : E.card ≤ if K.card < r then n-2 else 0 := by
      split
      · exact hh
      · next hge =>
        have hzero : E = ∅ := eq_empty_iff_forall_not_mem.mpr fun A ha =>
          hge ((hminK A (hf ha)).trans_lt (mem_filter.mp ha).2)
        simp [hzero]
    exact column_bound hF hW (by omega) hcard (fun _ ha he' =>
      le_of_not_gt fun h' => he' (mem_filter.mpr ⟨ha,h'⟩))
  · have hh := rooted_contact hF (mem_shortCore.mp hc).1 hw ho
    rw [hsize] at hh
    refine column_bound hF hW (by omega) (by unfold contactBudget; omega) ?_
    intro A ha ho'
    exact le_of_not_gt fun h' => ho' (mem_filter.mpr ⟨ha,
      (mem_shortCore.mp hc).2 A (mem_filter.mp ha).1 (by omega)⟩)

#print axioms column_pairs
#print axioms weight_bound
#print axioms column_bound
#print axioms small_columns
end Erdos272.Nonstarred.Cutoff820.AllOrders
