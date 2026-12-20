import Mathlib.Tactic

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset

/-- Identify adjacent end coordinates x and x+1. -/
def merge (x y : ℕ) := if y ≤ x then y else y-1

/-- A cut with witness R loses at most w intervals. No condition on
the lengths of the intervals after earlier identifications is needed. -/
theorem cut_loss (I : Finset (ℕ × ℕ)) (x R w : ℕ)
    (hleft : ∀ p ∈ I, p.2 ≤ x → p.1 ≤ R)
    (hright : ∀ p ∈ I, x < p.2 → R < p.1 + w) :
    I.card ≤ (I.image (fun p => (p.1,merge x p.2))).card + w := by
  let E := I.filter (fun p => p.2 = x+1 ∧ p.1 ≤ R)
  have he : E.card ≤ w := by
    apply le_trans (b := (Ioc R (R+w)).card)
    · apply card_le_card_of_injOn (fun p => p.1+w)
      · intro p hp
        obtain ⟨hi,hx,hp'⟩ := mem_filter.mp hp
        exact mem_Ioc.mpr ⟨hright p hi (by omega),by omega⟩
      · intro p hp q hq h
        have h1 := (mem_filter.mp hp).2.1
        have h2 := (mem_filter.mp hq).2.1
        change p.1+w = q.1+w at h
        exact Prod.ext (by omega) (by omega)
    · rw [Nat.card_Ioc]; omega
  have hi : Set.InjOn (fun p : ℕ × ℕ => (p.1,merge x p.2)) ↑(I \ E) := by
    intro p hp q hq heq
    obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
    obtain ⟨hq,hq'⟩ := mem_sdiff.mp hq
    have hp1 := hleft p hp
    have hq1 := hleft q hq
    simp only [E,mem_filter,hp,hq,true_and,not_and] at hp' hq'
    simp only [Prod.mk.injEq,merge] at heq
    apply Prod.ext heq.1
    split_ifs at heq <;> omega
  have h := card_le_card (image_subset_image (f := fun p : ℕ × ℕ => (p.1,merge x p.2))
    (show I \ E ⊆ I from sdiff_subset))
  rw [card_image_of_injOn hi] at h
  have hsum := card_sdiff_add_card_eq_card (show E ⊆ I from filter_subset _ _)
  omega

/-- Identifications of starts preserve a cut of width w at the image witness. -/
theorem preserve_cut (x R w a b : ℕ) (hw : 0 < w) (ha : a ≤ R) (hb : R < b+w) :
    merge x a ≤ merge x R ∧ merge x R < merge x b+w := by
  unfold merge
  split_ifs <;> omega

/-- Inversion up to the first forbidden number of cuts.
The argument uses each prefix, since the quadratic turns upwards. -/
theorem cut_inverse {n w p j : ℕ} (hw : 2*w < n+1) (hp : w*(n+1-w) < p)
    (h : ∀ i ≤ j, 4*p ≤ (n+1-i)^2 + 4*w*i) :
    j ≤ n-2*w-Nat.sqrt (4*(p-w*(n+1-w))-1) := by
  let a := p-w*(n+1-w)
  have ha : 1 ≤ a := by dsimp [a]; omega
  have he : a+w*(n+1-w)=p := Nat.sub_add_cancel hp.le
  have hj : j < n+1-2*w := by
    by_contra! hh
    have h0 := h (n+1-2*w) hh
    rw [show n+1-(n+1-2*w) = 2*w by omega] at h0
    nlinarith only [h0,hp,congrArg (fun t => w*t)
      (show n+1-2*w+w = n+1-w by omega)]
  let d := n+1-2*w-j
  have hd : d+j+2*w=n+1 := by dsimp [d]; omega
  have hh := h j le_rfl
  rw [show n+1-j=d+2*w by omega] at hh
  have hu : 4*a ≤ d^2 := by
    nlinarith only [he,hh,congrArg (fun t => w*t) (show n+1-w = d+j+w by omega)]
  have hs : Nat.sqrt (4*a-1) < d := by
    apply Nat.sqrt_lt.mpr
    rw [sq] at hu
    omega
  change j ≤ n-2*w-Nat.sqrt (4*a-1)
  omega

#print axioms cut_loss
#print axioms preserve_cut
#print axioms cut_inverse
end Erdos272.Nonstarred.Cutoff820.AllOrders
