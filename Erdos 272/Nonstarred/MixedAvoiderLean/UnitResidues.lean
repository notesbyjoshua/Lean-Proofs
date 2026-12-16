import Nonstarred.MixedAvoiderLean.UnitWindow
import Nonstarred.RefinedTailLean.EndpointCount

namespace Erdos272.Nonstarred

open Finset

theorem residue_two_intervals_upper {B : Finset ℕ} {k r a b u v : ℕ} (hk : 0 < k)
    (hB : ∀ t ∈ B, t % k = r) (hdis : Disjoint (Icc a b) (Icc u v)) :
    (((Icc a b ∪ Icc u v)∩B).card : ℝ) ≤
      ((Icc a b ∪ Icc u v).card : ℝ)/(k : ℝ)+2 := by
  have hcap (a b : ℕ) :
      (((Icc a b)∩B).card : ℝ) ≤ ((Icc a b).card : ℝ)/(k : ℝ)+1 := by
    have hsub : (Icc a b)∩B ⊆ (Icc a b).filter fun t => t % k = r := by
      intro t ht
      obtain ⟨hi,hb⟩ := mem_inter.mp ht
      exact mem_filter.mpr ⟨hi,hB t hb⟩
    have h := (card_le_card hsub).trans residue_interval_card
    have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
    have hh : (((b-a)/k : ℕ) : ℝ) ≤ ((Icc a b).card : ℝ)/k := by
      apply (le_div_iff₀ hk').mpr
      have he : b-a ≤ (Icc a b).card := by rw [Nat.card_Icc]; omega
      exact_mod_cast ((Nat.div_mul_le_self (b-a) k).trans he)
    have h' : (((Icc a b)∩B).card : ℝ) ≤ ((b-a)/k : ℕ)+1 := by exact_mod_cast h
    linarith only [hh,h']
  rw [union_inter_distrib_right, card_union_of_disjoint hdis,
    card_union_of_disjoint (hdis.mono inter_subset_left inter_subset_left),
    Nat.cast_add,Nat.cast_add,add_div]
  linarith only [hcap a b,hcap u v]

theorem unit_window_residue_upper {n c k r : ℕ} {F : Finset (Finset ℕ)} {B : Finset ℕ}
    (hF : Admissible n F) (hc : c ∈ Icc 1 n) (hk : 0 < k)
    (hB : ∀ t ∈ B, t % k = r) :
    let I := unitWindow n c F
    let O := noncentralGround n c \ I
    ((I∩B).card : ℝ) ≤ (I.card : ℝ)/(k : ℝ)+2 ∧
      ((O∩B).card : ℝ) ≤ (O.card : ℝ)/(k : ℝ)+2 := by
  dsimp only
  let L := rootedLeft n c F 1
  let R := rootedRight n c F 1
  have ⟨hL,hR⟩ := rooted_window_endpoint_bounds hF hc (d := 1) (by decide)
  simp only [mul_one] at hL hR
  change L+1 ≤ c at hL
  change c+R ≤ n at hR
  have hc' := mem_Icc.mp hc
  have hi : unitWindow n c F = Icc (c-L) (c-1) ∪ Icc (c+1) (c+R) := by
    ext t
    simp only [unitWindow, mem_erase, mem_Icc, mem_union,L,R]
    omega
  have ho : noncentralGround n c \ unitWindow n c F =
      Icc 1 (c-L-1) ∪ Icc (c+R+1) n := by
    ext t
    simp only [noncentralGround,unitWindow,mem_erase,mem_sdiff,mem_Icc,mem_union,L,R]
    omega
  have hdis (a b u v : ℕ) (hbu : b < u) : Disjoint (Icc a b) (Icc u v) := by
    rw [disjoint_left]
    intro t ht hu
    exact (not_le_of_gt hbu) ((mem_Icc.mp hu).1.trans (mem_Icc.mp ht).2)
  constructor
  · rw [hi]
    exact residue_two_intervals_upper hk hB (hdis _ _ _ _ (by omega))
  · rw [ho]
    exact residue_two_intervals_upper hk hB (hdis _ _ _ _ (by omega))

theorem ap_step_in_one_residue {B : Finset ℕ} {k : ℕ} (hB : APWithStep B k) :
    ∃ r, ∀ t ∈ B, t % k = r := by
  obtain ⟨a,_,_,hr⟩ := hB
  refine ⟨a % k,?_⟩
  intro t ht
  obtain ⟨i,_,rfl⟩ := (hr _).mp ht
  simp [Nat.add_mod]

#print axioms unit_window_residue_upper

end Erdos272.Nonstarred
