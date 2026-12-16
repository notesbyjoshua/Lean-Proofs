import Nonstarred.NearStarLean.RootedBudget
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace Erdos272.Nonstarred

open Finset

theorem rooted_avoider_partition {F : Finset (Finset ℕ)} {c : ℕ} :
    (rootedMembers F c).card + (F.filter fun B => c ∉ B).card = F.card :=
  filter_card_add_filter_neg_card_eq_card (fun B => c ∈ B)

theorem refined_deficit_from_rooted_estimates {n c : ℕ} {F : Finset (Finset ℕ)}
    (hn : 1 ≤ n) (hsize : n.choose 2 + 2 ≤ F.card) {B : Finset ℕ}
    (H e energy span largeAP crooked : ℝ)
    (hwindow : ((rootedMembers F c).card : ℝ) + (53/1000 : ℝ)*energy ≤
      (n.choose 2 : ℝ) + (354/100 : ℝ)*n*H+n)
    (hspan : span ≤ (n : ℝ)*H)
    (hAP : largeAP ≤ energy/4+span)
    (hhit : crooked + ((n-1-B.card).choose 2 : ℝ) ≤ ((n-1 : ℕ).choose 2 : ℝ) + (n : ℝ)*e)
    (hroot : ((rootedMembers F c).card : ℝ) ≤ (n : ℝ)-1+largeAP+crooked) :
    ((n-1-B.card).choose 2 : ℝ) ≤
      (1+1/(212/1000 : ℝ)) * ((F.filter fun B => c ∉ B).card : ℝ) +
      (1/(212/1000 : ℝ)) * ((354/100 : ℝ)*n*H+n) +
      (n : ℝ)*H + (n : ℝ)*e := by
  have hs : (n.choose 2 : ℝ)+2 ≤ (F.card : ℝ) := by exact_mod_cast hsize
  have hsplit : ((rootedMembers F c).card : ℝ) + ((F.filter fun B => c ∉ B).card : ℝ) =
      (F.card : ℝ) := by exact_mod_cast (rooted_avoider_partition (F := F) (c := c))
  have hPascal : ((n-1 : ℕ).choose 2 : ℝ) + (n : ℝ)-1 = (n.choose 2 : ℝ) := by
    have he : (n-1).succ = n := by omega
    have hp := Nat.choose_succ_succ (n-1) 1
    rw [he, Nat.choose_one_right] at hp
    have hr : (n.choose 2 : ℝ) = ((n-1 : ℕ) : ℝ) + ((n-1 : ℕ).choose 2 : ℝ) := by
      exact_mod_cast hp
    rw [Nat.cast_sub hn, Nat.cast_one] at hr
    linarith
  linarith

theorem refined_deficit_from_normalized_budget {n q : ℕ} {r H e R : ℝ}
    (havoid : r ≤ (n : ℝ)*R)
    (hscalar : (1+1/(212/1000 : ℝ))*R +
      (1/(212/1000 : ℝ))*((354/100 : ℝ)*H+1)+H+e ≤ (4464/100000 : ℝ)*n)
    (hdef : (q.choose 2 : ℝ) ≤
      (1+1/(212/1000 : ℝ))*r +
      (1/(212/1000 : ℝ))*((354/100 : ℝ)*n*H+n) + (n : ℝ)*H + (n : ℝ)*e) :
    (q.choose 2 : ℝ) ≤ (4464/100000 : ℝ)*(n : ℝ)^2 := by
  have h := mul_le_mul_of_nonneg_left hscalar (Nat.cast_nonneg (α := ℝ) n)
  nlinarith


theorem rooted_hit_slot_count {n c e : ℕ} {B : Finset ℕ}
    {F Z : Finset (Finset ℕ)} (hc : c ∈ Icc 1 n)
    (hB : B ⊆ noncentralGround n c)
    (hZ : Z ⊆ F) (he : (F \ Z).card ≤ e)
    (pair : Finset ℕ → Finset ℕ)
    (hpair : ∀ A ∈ Z, pair A ∈ (noncentralGround n c).powersetCard 2 ∧
      (pair A ∩ B).Nonempty)
    (hinj : Set.InjOn pair (↑Z : Set (Finset ℕ))) :
    F.card + (n-1-B.card).choose 2 ≤ (n-1).choose 2 + e := by
  let V := noncentralGround n c
  have hv : V.card = n-1 := by
    dsimp [V, noncentralGround]
    rw [card_erase_of_mem hc, Nat.card_Icc]
    omega
  let Q := V.powersetCard 2
  let M := (V \ B).powersetCard 2
  have hMQ : M ⊆ Q := by
    intro S hS
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hS
    exact mem_powersetCard.mpr ⟨hsub.trans sdiff_subset,hcard⟩
  have hz : Z.card ≤ (Q \ M).card := by
    refine card_le_card_of_injOn pair ?_ hinj
    intro A hA
    obtain ⟨hground, x, hx⟩ := hpair A hA
    refine mem_sdiff.mpr ⟨hground, fun hmiss => ?_⟩
    have hs := (mem_powersetCard.mp hmiss).1 (mem_inter.mp hx).1
    exact (mem_sdiff.mp hs).2 (mem_inter.mp hx).2
  have hsplit := card_sdiff_add_card_eq_card hMQ
  have hsplit' := card_sdiff_add_card_eq_card hZ
  have hcardQ : Q.card = (n-1).choose 2 := by dsimp [Q]; rw [card_powersetCard,hv]
  have hcardM : M.card = (n-1-B.card).choose 2 := by
    dsimp [M]
    rw [card_powersetCard, card_sdiff (show B ⊆ V from hB),hv]
  omega

#print axioms rooted_hit_slot_count
#print axioms refined_deficit_from_rooted_estimates
#print axioms refined_deficit_from_normalized_budget

end Erdos272.Nonstarred
