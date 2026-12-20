import Nonstarred.Cutoff820.AllOrders.TripleGraph
import Nonstarred.Cutoff820.AllOrders.Wings
import Nonstarred.Cutoff820.AllOrders.FinalRange

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset

private theorem pair_count (k : ℕ) : 2 * k.choose 2 + k = k^2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.choose_succ_succ' k 1,Nat.choose_one_right,show (1:ℕ)+1 = 2 from rfl]
    nlinarith

def missing (U : Finset ℕ) (E : Finset (Finset ℕ)) := U.powersetCard 2 \ E

variable {n c : ℕ} {F S E Q : Finset (Finset ℕ)} {U P A B W : Finset ℕ}

theorem missing_from_omitter (hF : Admissible n F) (hw : W ∈ F) (hc : c ∉ W)
    (ht : ∀ e ∈ E, insert c e ∈ F)
    (hn : 819 ≤ U.card) (hs : 3*U.card ≤ 10*(U.card-W.card)+4) :
    9*U.card^2 + 56 ≤ 200*(missing U E).card + 54*U.card := by
  have sub : (U \ W).powersetCard 2 ⊆ missing U E := by
    intro e he
    refine mem_sdiff.mpr ⟨powersetCard_mono sdiff_subset he,?_⟩
    intro h
    obtain ⟨x,hmeet⟩ := admissible_members_meet hF hw (ht e h)
    obtain ⟨hx,h'⟩ := mem_inter.mp hmeet
    rcases mem_insert.mp h' with rfl | h'
    · exact hc hx
    · exact (mem_sdiff.mp ((mem_powersetCard.mp he).1 h')).2 hx
  have h := card_le_card sub
  rw [card_powersetCard] at h
  have hh : 3*U.card ≤ 10*(U \ W).card + 4 := by
    have := le_card_sdiff W U
    omega
  have h₁ : 10*(U \ W).card + 3*U.card ≥ 14 := by omega
  have h₂ := Nat.mul_le_mul_left (10*(U \ W).card+3*U.card-14) hh
  have e := Nat.sub_add_cancel h₁
  nlinarith only [h,h₂,pair_count (U \ W).card,
    congrArg (fun t => t*U.card) e,congrArg (fun t => t*(U \ W).card) e,e]

/-- Conditional assembly of the final range. The two wings and the price
inequality must still be supplied by the geometric part of the proof. -/
theorem last_branch (hn : 820 ≤ n) (hF : Admissible n F)
    (hsize : U.card = n-1) (hs : S ⊆ crookedMembers F)
    (ha : ∀ D ∈ S, c ∉ D) (board : ∀ D ∈ S, D ⊆ U)
    (hu : E ⊆ U.powersetCard 2) (ht : ∀ e ∈ E, insert c e ∈ F)
    (hp : P ⊆ U) (hpairs : ∀ x ∈ P, ({c,x} : Finset ℕ) ∈ F)
    (hd : U.card < P.card + E.card)
    (hw : W ∈ F) (hc : c ∉ W) (hfar : 3*U.card ≤ 10*(U.card-W.card)+4)
    (hdis : Disjoint A B) (hab : A ∪ B ⊆ U)
    (hA : A.powersetCard 2 ⊆ missing U E) (hB : B.powersetCard 2 ⊆ missing U E)
    (hq : Q ⊆ missing U E) (cross : ∀ e ∈ Q, ∃ x ∈ A, ∃ y ∈ B, e = {x,y})
    (price : 200*F.card + 28*(missing U E).card ≤
      200*(n.choose 2+1) + 261*U.card + 200*(P.card+S.card) + 28*Q.card) :
    F.card < n.choose 2 + 1 := by
  have hm : (missing U E).card + E.card = U.card.choose 2 :=
    (card_sdiff_add_card_eq_card hu).trans (card_powersetCard _ _)
  have h := pair_omitter_budget (m := (missing U E).card) hF hs ha board
    (fun _ he => (mem_powersetCard.mp (hu he)).1) (fun _ he => (mem_powersetCard.mp (hu he)).2)
    ht (by omega) hp hpairs hd (by rw [hm,pair_count])
  exact final_range (by omega : 819 ≤ U.card)
    (missing_from_omitter hF hw hc ht (by omega) hfar) h
    (wing_discount hdis hab hA hB hq cross) price

#print axioms missing_from_omitter
#print axioms last_branch
end Erdos272.Nonstarred.Cutoff820.AllOrders
