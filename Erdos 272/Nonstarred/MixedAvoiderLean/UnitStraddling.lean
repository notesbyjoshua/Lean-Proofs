import Nonstarred.MixedAvoiderLean.UnitResidues
import Nonstarred.MixedAvoiderLean.OneSided

namespace Erdos272.Nonstarred

open Finset

set_option maxHeartbeats 900000 in
theorem actual_unit_straddling_residue_count {n c k : ℕ}
    {F : Finset (Finset ℕ)} {B : Finset ℕ} {pairs higher : ℝ}
    (hF : Admissible n F) (hc : c ∈ Icc 1 n) (hk : 0 < k)
    (hB : APWithStep B k) (hBc : c ∉ B)
    (hE : ∃ E : Finset (Finset ℕ), (E.card : ℝ) ≤ n*tailExceptions (Real.log n) ∧
      ∀ A ∈ rootedMembers (crookedMembers F) c, A ∉ E → hittingDefect A B c)
    (hcover : (F.card : ℝ) ≤ (nonAPAvoiders F c).card +
      (rootedMembers (crookedMembers F) c).card + (rootedCells n c F 1).card + pairs + higher)
    {q : ℝ} (hq₀ : 1/4 ≤ q) (hqstep : 1/(k : ℝ)-1/(2*(k : ℝ)^2) ≤ q) :
    (F.card : ℝ) ≤ q*(n : ℝ)^2+(nonAPAvoiders F c).card+
      n*tailExceptions (Real.log n)+pairs+higher+5*n := by
  obtain ⟨E,hEc,hgood⟩ := hE
  obtain ⟨Z,hZ,hZe,pair,hpair,hprivate⟩ :=
    actual_rooted_hitting_catalogue hF hBc ⟨E,le_rfl,hgood⟩
  let G := noncentralGround n c
  let I := unitWindow n c F
  let O := G \ I
  let Q := Z.image pair
  let D := Q \ I.powersetCard 2
  have hi : I ⊆ G := (unit_window_ground hF hc).1
  have hIO : I∪O = G := union_sdiff_of_subset hi
  have ht : I.card+O.card ≤ n := by
    have h := card_sdiff_add_card_eq_card hi
    have hG : G.card = n-1 := by
      dsimp [G,noncentralGround]
      rw [card_erase_of_mem hc,Nat.card_Icc]
      omega
    change O.card+I.card = G.card at h
    omega
  have htr : (I.card : ℝ)+(O.card : ℝ) ≤ n := by exact_mod_cast ht
  have hq : ∀ S ∈ Q, S ∈ G.powersetCard 2 ∧ (S∩B).Nonempty ∧
      ¬ CoveredByRootedAP F c S := by
    intro S hS
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hS
    exact hpair A hA
  have hD : D ⊆ (I∪O).powersetCard 2 := by
    rw [hIO]
    exact fun _ h => (hq _ (mem_sdiff.mp h).1).1
  have houtside := outside_hitting_pairs_real hD
    (fun S hS => (hq S (mem_sdiff.mp hS).1).2.1) (fun S hS hiS =>
      (mem_sdiff.mp hS).2 (mem_powersetCard.mpr ⟨hiS,(mem_powersetCard.mp (hD hS)).2⟩))
  have hunit := unit_window_packing hF hc (Q := Q) (fun S hS => (hq S hS).2.2)
  dsimp only at hunit houtside
  change ((rootedCells n c F 1).card : ℝ)+((Q∩I.powersetCard 2).card : ℝ) ≤
    (I.card : ℝ)^2/4+I.card at hunit
  have hunit' : ((rootedCells n c F 1).card : ℝ)+((Q∩I.powersetCard 2).card : ℝ) ≤
      (I.card : ℝ)^2/4+n := by linarith [show 0 ≤ (O.card : ℝ) by positivity]
  have hQcard : Q.card = Z.card := card_image_of_injOn hprivate
  have hDcard : (D.card : ℝ)+((Q∩I.powersetCard 2).card : ℝ) = (Z.card : ℝ) := by
    exact_mod_cast ((card_sdiff_add_card_inter Q (I.powersetCard 2)).trans hQcard)
  have hZbound : ((rootedMembers (crookedMembers F) c).card : ℝ) ≤ (Z.card : ℝ)+E.card := by
    have ht := card_sdiff_add_card_eq_card hZ
    exact_mod_cast (show (rootedMembers (crookedMembers F) c).card ≤ Z.card+E.card by omega)
  have hcover' : (F.card : ℝ) ≤ (nonAPAvoiders F c).card + E.card+pairs+
      (((rootedCells n c F 1).card : ℝ)+((Q∩I.powersetCard 2).card : ℝ))+D.card+higher := by
    linarith only [hcover,hDcard,hZbound]
  obtain ⟨r,hr⟩ := ap_step_in_one_residue hB
  obtain ⟨ha,hb⟩ := unit_window_residue_upper hF hc hk hr
  have hbU : ((O∩B).card : ℝ) ≤ O.card := by exact_mod_cast card_le_card inter_subset_left
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hI₀ : 0 ≤ (I.card : ℝ) := by positivity
  have hO₀ : 0 ≤ (O.card : ℝ) := by positivity
  have herror := outside_hitting_pair_residue_error hI₀ hO₀
    (by positivity) hbU hk' ha hb
  have hv := mul_le_mul_of_nonneg_right hqstep
    (show 0 ≤ 2*(I.card : ℝ)*O.card+(O.card : ℝ)^2 by positivity)
  have hw := mul_le_mul_of_nonneg_right hq₀ (sq_nonneg (I.card : ℝ))
  have hspan := mul_le_mul htr htr (add_nonneg hI₀ hO₀) (Nat.cast_nonneg n)
  have hspan' := mul_le_mul_of_nonneg_left hspan (show 0 ≤ q by linarith)
  nlinarith only [hcover',hEc,hunit',houtside,herror,hv,hw,hspan',htr,hI₀]

theorem refined_step_at_least_three_from_family_cover {n c k : ℕ}
    {F : Finset (Finset ℕ)} {B : Finset ℕ} {pairs higher : ℝ}
    (hn : 1220000 ≤ n) (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hsize : n.choose 2+2 ≤ F.card) (hk : 3 ≤ k) (hB : APWithStep B k) (hBc : c ∉ B)
    (hE : ∃ E : Finset (Finset ℕ), (E.card : ℝ) ≤ n*tailExceptions (Real.log n) ∧
      ∀ A ∈ rootedMembers (crookedMembers F) c, A ∉ E → hittingDefect A B c)
    (hcover : (F.card : ℝ) ≤ (nonAPAvoiders F c).card +
      (rootedMembers (crookedMembers F) c).card + (rootedCells n c F 1).card + pairs + higher)
    (hcrooked : ((nonAPAvoiders F c).card : ℝ) ≤ 105*n)
    (hpairs : pairs ≤ n) (hhigher : higher ≤ (n : ℝ)^2/6+n*(1+Real.log n)+n) :
    False := by
  have hk' : 3 ≤ (k : ℝ) := by exact_mod_cast hk
  have hq' : 1/(k : ℝ)-1/(2*(k : ℝ)^2) ≤ 5/18 := by
    have hk₀ : 0 < (k : ℝ) := by linarith
    apply le_of_mul_le_mul_right _ (show 0 < (k : ℝ)^2 by positivity)
    have he : (1/(k : ℝ)-1/(2*(k : ℝ)^2))*(k : ℝ)^2 = (k : ℝ)-1/2 := by
      field_simp
      <;> ring
    rw [he]
    nlinarith only [hk',sq_nonneg ((k : ℝ)-3)]
  have hcount := actual_unit_straddling_residue_count hF hc (by omega) hB hBc hE
    hcover (q := 5/18) (by norm_num) hq'
  have hn' : 1220000 ≤ (n : ℝ) := by exact_mod_cast hn
  have hsize' : (n : ℝ)^2/2-n/2 ≤ F.card := by
    have hs : (n.choose 2 : ℝ) ≤ F.card := by exact_mod_cast (show n.choose 2 ≤ F.card by omega)
    rw [Nat.cast_choose_two] at hs
    linarith only [hs]
  have hm := mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
    (Real.log_nonneg (show 1 ≤ (n : ℝ) by linarith))
  have hsq := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (1+Real.log n))
  apply straddling_excluded_from_count hn' hsize'
  nlinarith only [hcount,hcrooked,hpairs,hhigher,hm,hsq,hn',sq_nonneg (n : ℝ)]

#print axioms actual_unit_straddling_residue_count
#print axioms refined_step_at_least_three_from_family_cover

end Erdos272.Nonstarred
