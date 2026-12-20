import Nonstarred.Cutoff820.AllOrders.FiniteFormula
import Nonstarred.Cutoff820.AllOrders.FiniteCuts
import Nonstarred.Cutoff820.AllOrders.ScaledPitch

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

variable {n d c E : ℕ} {S : Finset (Finset ℕ)} {l r : Finset ℕ → ℕ}
variable {U V : Finset ℕ}

theorem residue_piece (hd : 0 < d) (hm : ∀ x ∈ U, ∀ y ∈ U, x ≡ y [MOD d])
    (hv : ∀ x ∈ U, ∀ y ∈ U, Icc x y ⊆ V) : U.card*d+1 ≤ V.card+d := by
  rcases U.eq_empty_or_nonempty with he|hne
  · rw [he,card_empty,zero_mul]; omega
  let a := U.min' hne
  let b := U.max' hne
  have ha : a ∈ U := min'_mem _ _
  have hb : b ∈ U := max'_mem _ _
  have lo (x) (hx : x ∈ U) : a ≤ x := min'_le _ _ hx
  have eq (x) (hx : x ∈ U) : (x-a)/d*d = x-a :=
    Nat.div_mul_cancel ((Nat.modEq_iff_dvd' (lo x hx)).mp (hm a ha x hx))
  have h : U.card ≤ (b-a)/d+1 := by
    rw [← card_range ((b-a)/d+1)]
    apply card_le_card_of_injOn (fun x => (x-a)/d)
    · intro x hx
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (Nat.sub_le_sub_right (le_max' U x hx) a)))
    · intro x hx y hy e
      change (x-a)/d = (y-a)/d at e
      have he := eq x hx
      rw [e,eq y hy] at he
      have := lo x hx
      have := lo y hy
      omega
  have he := Nat.mul_le_mul_right d h
  rw [Nat.succ_mul,eq b hb] at he
  have hh := card_le_card (hv a ha b hb)
  rw [Nat.card_Icc] at hh
  have := lo b hb
  omega

def lineCap (n E d : ℕ) :=
  if E = 0 then 0 else min (PitchPack.capacity n d) (1+(E+d-1)/d)

/-- Count sites on a residue line outside a union of pivot intervals.
The two sides can each lose at most d-1 sites in rounding. -/
theorem IntervalFrame.line_cap (h : IntervalFrame n c S l r) (hd : 0 < d)
    (hb : U ⊆ Icc 1 n) (hm : ∀ x ∈ U, ∀ y ∈ U, x ≡ y [MOD d])
    (ho : Disjoint U (S.biUnion id)) (he : n ≤ (S.biUnion id).card + E) :
    U.card ≤ lineCap n E d := by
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
  unfold lineCap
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
  rw [add_comm,← Nat.sub_le_iff_le_add,Nat.le_div_iff_mul_le hd,Nat.sub_mul,one_mul]
  omega

#print axioms residue_piece
#print axioms IntervalFrame.line_cap
end Erdos272.Nonstarred.Cutoff820.AllOrders

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical
variable {F : Finset (Finset ℕ)} {n L m p N : ℕ}

/-- Retain the actual long rows when a family may contain rows below m. -/
theorem length_transfer (hF : Admissible n F) (hm : m ≤ L) :
    (longOrdinary F m).card + lengthStock n L ≤ lengthStock n m + (longOrdinary F L).card := by
  let A := longOrdinary F m
  let B := longOrdinary F L
  let D := (ordinaryRows F).filter fun I => m ≤ I.card ∧ I.card < L
  have h : A ⊆ D ∪ B := by
    intro I hi
    obtain ⟨h₀,h₁⟩ := mem_filter.mp hi
    rcases lt_or_ge I.card L with hl|hl
    · exact mem_union_left _ (mem_filter.mpr ⟨h₀,h₁,hl⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨h₀,hl⟩)
  have he := (card_le_card h).trans (card_union_le _ _)
  have hs : D.card + lengthStock n L ≤ lengthStock n m := ordinary_short_stock hF hm
  change A.card + _ ≤ _ + B.card
  omega

theorem transfer_union (hF : Admissible n F) (hm : 1 ≤ m) (hl : m ≤ L)
    (hp : p ≤ (longOrdinary F m).card)
    (h : N = 0 ∨ stockValue n m + stockValue (N-1) L < p + stockValue n L) :
    N ≤ ((longOrdinary F L).biUnion id).card := by
  rcases h with rfl|h
  · exact Nat.zero_le _
  rw [← stock_eval _ _ hm,← stock_eval _ _ (hm.trans hl),← stock_eval _ _ (hm.trans hl)] at h
  apply le_of_not_gt
  intro he
  have hs := (ordinary_union_stock (S := longOrdinary F L) (L := L) hF
    (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)).trans (stock_mono L (Nat.le_sub_one_of_lt he))
  have := length_transfer hF hl
  omega

theorem exterior_line {U : Finset ℕ} {d : ℕ} (hF : Admissible n F)
    (hm : 1 ≤ m) (hl : m ≤ L) (hp : p ≤ (longOrdinary F m).card)
    (h : N = 0 ∨ stockValue n m + stockValue (N-1) L < p + stockValue n L)
    (hd : 0 < d) (hb : U ⊆ Icc 1 n) (hr : ∀ x ∈ U, ∀ y ∈ U, x ≡ y [MOD d])
    (ho : Disjoint U ((longOrdinary F L).biUnion id)) : U.card ≤ lineCap n (n-N) d := by
  have := transfer_union hF hm hl hp h
  obtain ⟨c,l,r,hframe⟩ := ordinary_frame hF
    (show longOrdinary F L ⊆ ordinaryRows F from filter_subset _ _)
  exact hframe.line_cap hd hb hr ho (by omega)

#print axioms length_transfer
#print axioms transfer_union
#print axioms exterior_line
end Erdos272.Nonstarred.Cutoff820.AllOrders
