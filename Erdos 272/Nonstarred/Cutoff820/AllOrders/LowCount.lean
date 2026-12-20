import Nonstarred.Cutoff820.AllOrders.Rank
import Nonstarred.Cutoff820.AllOrders.BlockCount

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical
variable {F C E : Finset (Finset ℕ)} {n b u : ℕ}

theorem window_count (hF : Admissible n F) (hc : C ⊆ crookedMembers F)
    (hb : 2*u+2 ≤ b) (hs : ∀ A ∈ C, b ≤ A.card)
    (hu : ∀ A ∈ C, deficit A ≤ u) :
    C.card*(b-2*u-1) ≤ windowCap n b u := by
  have hf : C ⊆ F := hc.trans (filter_subset _ _)
  have info (A) : ∃ P d, A ∈ C → CoreAt A P d u ∧
      b-2*u-1 ≤ ((windows n b u).filter (fun p => d = p.1 ∧ block p.2 p.1 (u+2) ⊆ P)).card := by
    by_cases h : A ∈ C
    · obtain ⟨L⟩ := layout_of_deficit (nonempty_iff_ne_empty.mpr (hF.1.2 A (hf h))) (hu A h)
      exact ⟨L.core,L.pitch,fun _ => ⟨L.isCore,L.windows_lower
        (fun z hz => mem_Icc.mpr (hF.1.1.1 A (hf h) z hz)) hb (hs A h)⟩⟩
    · exact ⟨∅,0,fun g => (h g).elim⟩
  choose P d h using info
  let R := fun A (p : Σ _ : ℕ, ℕ) => d A = p.1 ∧ block p.2 p.1 (u+2) ⊆ P A
  have cap (p) (hp : p ∈ windows n b u) : (C.filter (fun A => R A p)).card ≤ n-(u+2) := by
    let S := C.filter (fun A => R A p)
    have sub : S ⊆ C := filter_subset _ _
    have hd : 0 < p.1 := (mem_Icc.mp (mem_sigma.mp hp).1).1
    have core (A) (ha : A ∈ S) : CoreAt A (P A) p.1 u := by
      rw [← (mem_filter.mp ha).2.1]
      exact (h A (sub ha)).1
    let K := block p.2 p.1 (u+2)
    have hs' (A) (ha : A ∈ S) : K ⊆ P A := (mem_filter.mp ha).2.2
    have outside (A) (ha : A ∈ S) : A \ P A ⊆ Icc 1 n \ K := by
      intro t ht
      obtain ⟨a,b'⟩ := mem_sdiff.mp ht
      exact mem_sdiff.mpr ⟨mem_Icc.mpr (hF.1.1.1 A (hf (sub ha)) t a),
        fun g => b' (hs' A ha g)⟩
    have hh := clique_labels hF (sub.trans hc) P core
      (fun A ha B hh _ => block_shared hd (hs' A ha) (hs' B hh)) _ outside
    have he := hh.1.trans hh.2
    rcases S.eq_empty_or_nonempty with hem|⟨A,ha⟩
    · change S.card ≤ _
      simp [hem]
    have hk : K ⊆ Icc 1 n := (hs' A ha).trans ((core A ha).sub.trans
      (fun t ht => mem_Icc.mpr (hF.1.1.1 A (hf (sub ha)) t ht)))
    rw [card_sdiff hk,Nat.card_Icc,Nat.add_sub_cancel,show K.card = u+2 from block_card _ _ hd] at he
    exact he
  have low := sum_le_sum (s := C) (fun A hA => (h A hA).2)
  have high := sum_le_sum cap
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at low
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at high
  have flip : (∑ A ∈ C, ((windows n b u).filter (R A)).card) =
      ∑ p ∈ windows n b u, (C.filter (fun A => R A p)).card := by
    have aux {α : Type} (S : Finset α) (f : α → Prop) [DecidablePred f] :
        (S.filter f).card = ∑ x ∈ S, if f x then 1 else 0 := by rw [sum_boole,Nat.cast_id]
    simp only [aux]
    rw [sum_comm]
  have hwin : (windows n b u).card = ∑ d ∈ Icc 1 ((n-1)/(b-u-1)), (n-(u+1)*d) := by
    simp [windows,card_sigma,Nat.card_Icc]
  rw [hwin] at high
  exact low.trans (flip.le.trans high)

theorem low_count_bound (hF : Admissible n F) (hb : 2*u+2 ≤ b)
    (hs : ∀ A ∈ crookedMembers F, A ∉ E → b ≤ A.card) :
    lowCount F E u ≤ windowCap n b u / (b-2*u-1) := by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < b-2*u-1)).mpr
  exact window_count hF ((filter_subset _ _).trans sdiff_subset) hb
    (fun A ha => hs A (mem_sdiff.mp (mem_filter.mp ha).1).1 (mem_sdiff.mp (mem_filter.mp ha).1).2)
    (fun _ ha => (mem_filter.mp ha).2)

#print axioms low_count_bound
end Erdos272.Nonstarred.Cutoff820.AllOrders

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

def rankFee (a k h : ℕ) :=
  (Icc 3 k).sup fun u =>
    (weightDen a k h * runValue u - runValue k * runWeight a h u + (u-3))/(u-2)

theorem fee_valid (a k h u : ℕ) (hu : 3 ≤ u) (hk : u ≤ k) :
    weightDen a k h * runValue u ≤ rankFee a k h*(u-2) + runValue k*runWeight a h u := by
  let x := weightDen a k h * runValue u - runValue k * runWeight a h u
  have hle : (x+(u-3))/(u-2) ≤ rankFee a k h :=
    le_sup (f := fun t => (weightDen a k h * runValue t -
      runValue k * runWeight a h t + (t-3))/(t-2)) (mem_Icc.mpr ⟨hu,hk⟩)
  have hh := (Nat.div_lt_iff_lt_mul (by omega : 0 < u-2)).mp (Nat.lt_succ_of_le hle)
  rw [Nat.succ_mul] at hh
  unfold x at hh
  omega

def fullRowPrice (a k : ℕ) :=
  max (rowFloor a k) (max (plainRank a k)
    ((Icc 2 (min 9 a)).sup fun h =>
      if 0 < weightDen a k h then weightedRank a k h (rankFee a k h) else 0))

theorem full_row (A : Finset ℕ) : fullRowPrice A.card (longest A) ≤ (intrinsic A).card := by
  have := consecutive_price A
  refine max_le (max_le (by omega) (sieve_price A)) (max_le (plain_rank_price A) ?_)
  apply Finset.sup_le_iff.mpr
  intro h _
  dsimp only
  split
  · next hd => exact weighted_rank_price A hd (fee_valid _ _ h)
  · exact Nat.zero_le _

noncomputable def fullTable (n b i : ℕ) :=
  ((range (n.choose 3+1)).filter fun v =>
    ∀ a k : ℕ, b ≤ a → a ≤ n → 2 ≤ k → k+i ≤ a → v ≤ fullRowPrice a k).sup id

theorem full_mono (n b : ℕ) : Monotone (fullTable n b) := by
  intro i j hij
  apply Finset.sup_mono
  intro v hv
  obtain ⟨hr,hv⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hr,fun a k ha hn hk hj => hv a k ha hn hk (by omega)⟩

theorem full_price_row {n b : ℕ} {A : Finset ℕ} (hb : 2 ≤ b) (hs : b ≤ A.card)
    (hn : A.card ≤ n) (ha : ¬NonemptyAP A) (j : ℕ) :
    1 ≤ deficit A ∧ fullTable n b (min (deficit A) j) ≤ (intrinsic A).card := by
  have hd := (fee_lower ha hb hs j).1
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < A.card by omega)
  have hp : ({x,y} : Finset ℕ) ⊆ A := insert_subset hx (singleton_subset_iff.mpr hy)
  have hk : 2 ≤ longest A := by
    rw [← card_pair hxy]
    exact le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hp,
      nonemptyAP_of_card_le_two ⟨x,by simp⟩ (card_pair hxy).le⟩)
  refine ⟨hd,?_⟩
  apply Finset.sup_le_iff.mpr
  intro v hv
  unfold deficit at *
  exact ((mem_filter.mp hv).2 _ _ hs hn hk (by omega)).trans (full_row A)

def lowCap (n b i : ℕ) := windowCap n b i / (b-2*i-1)

theorem full_partition {F E : Finset (Finset ℕ)} {n b j e : ℕ}
    (hF : Admissible n F) (hb : 2 ≤ b) (hj : 2*j ≤ b)
    (he : E.card ≤ e) (hs : ∀ A ∈ crookedMembers F, A ∉ E → b ≤ A.card) :
    fullTable n b j * (crookedMembers F).card ≤
      (n.choose 3 - ((occupied n F).card + (n-1)^2/4)) + fullTable n b j * e +
      ∑ i ∈ Ico 1 j, (fullTable n b (i+1)-fullTable n b i)*lowCap n b i := by
  have h := family_stock hF (show crookedMembers F ⊆ F from filter_subset _ _)
  refine clipped_count (crookedMembers F) E deficit (fun A => (intrinsic A).card)
    (fullTable n b) (lowCap n b) 0 j _ e (full_mono n b) he
    (by change (∑ A ∈ crookedMembers F, (intrinsic A).card) ≤ _; omega)
    (fun _ _ _ => Nat.zero_le _) ?_ ?_
  · intro A ha hex
    have hle := card_le_card (on_board hF (Subset.refl (crookedMembers F)) A ha)
    rw [Nat.card_Icc,Nat.add_sub_cancel] at hle
    exact full_price_row hb (hs A ha hex) hle (mem_filter.mp ha).2 j
  · intro i hi
    have := (mem_Ico.mp hi).2
    exact low_count_bound hF (by omega : 2*i+2 ≤ b) hs

#print axioms full_row
#print axioms full_partition
end Erdos272.Nonstarred.Cutoff820.AllOrders
