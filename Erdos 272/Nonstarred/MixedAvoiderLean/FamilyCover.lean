import Nonstarred.MixedAvoiderLean.UnitStraddling
import Nonstarred.MixedAvoiderLean.HigherSteps
import Nonstarred.TransversalReduction

namespace Erdos272.Nonstarred

open Finset

def pairMembers (F : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  F.filter fun A => A.card = 2

theorem pair_member_count {n : ℕ} {F : Finset (Finset ℕ)} (hn : 3 ≤ n)
    (hF : Admissible n F) : (pairMembers F).card ≤ n := by
  let P := pairMembers F
  have hFsub : P ⊆ F := filter_subset _ _
  have hcard : ∀ A ∈ P, A.card = 2 := fun _ h => (mem_filter.mp h).2
  have hmeet : ∀ A ∈ P, ∀ B ∈ P, (A∩B).Nonempty := by
    intro A hA B hB
    by_cases he : A = B
    · subst B
      simpa using card_pos.mp (show 0 < A.card by rw [hcard A hA]; decide)
    · exact nonempty_iff_ne_empty.mpr
        (nonemptyAP_ne_empty (hF.1.1.2 A (hFsub hA) B (hFsub hB) he))
  by_cases hP : P.Nonempty
  · by_cases ht : ∃ a b c : ℕ, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
        ({a,b} : Finset ℕ) ∈ P ∧ ({b,c} : Finset ℕ) ∈ P ∧ ({a,c} : Finset ℕ) ∈ P
    · obtain ⟨a,b,c,hab,hbc,hca,h₁,h₂,h₃⟩ := ht
      have hsub : P ⊆ ({a,b,c} : Finset ℕ).powersetCard 2 := by
        intro A hA
        obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp (hcard A hA)
        have hp {u v : ℕ}
            (h₁' : (({u,v} : Finset ℕ)∩{a,b}).Nonempty)
            (h₂' : (({u,v} : Finset ℕ)∩{b,c}).Nonempty)
            (h₃' : (({u,v} : Finset ℕ)∩{a,c}).Nonempty) :
            u ∈ ({a,b,c} : Finset ℕ) := by
          by_contra hu
          have hu' : u ≠ a ∧ u ≠ b ∧ u ≠ c := by simpa using hu
          obtain ⟨x,hx⟩ := h₁'
          obtain ⟨y,hy⟩ := h₂'
          obtain ⟨z,hz⟩ := h₃'
          simp only [mem_inter,mem_insert,mem_singleton] at hx hy hz
          have hv₁ : v = a ∨ v = b := by
            rcases hx.1 with rfl | rfl
            · exact (hx.2.elim hu'.1 hu'.2.1).elim
            · exact hx.2
          have hv₂ : v = b ∨ v = c := by
            rcases hy.1 with rfl | rfl
            · exact (hy.2.elim hu'.2.1 hu'.2.2).elim
            · exact hy.2
          have hv₃ : v = a ∨ v = c := by
            rcases hz.1 with rfl | rfl
            · exact (hz.2.elim hu'.1 hu'.2.2).elim
            · exact hz.2
          rcases hv₁ with rfl | rfl
          · exact hv₂.elim hab (Ne.symm hca)
          · exact hv₃.elim (Ne.symm hab) hbc
        have hu := hp (hmeet _ hA _ h₁) (hmeet _ hA _ h₂) (hmeet _ hA _ h₃)
        have hv := hp (u := v) (v := u) (by simpa [pair_comm v u] using hmeet _ hA _ h₁)
          (by simpa [pair_comm v u] using hmeet _ hA _ h₂) (by simpa [pair_comm v u] using hmeet _ hA _ h₃)
        refine mem_powersetCard.mpr ⟨?_,card_pair huv⟩
        intro x hx
        simp only [mem_insert,mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have h := card_le_card hsub
      rw [card_powersetCard,card_insert_of_not_mem (by simp [hab,hca.symm]),card_pair hbc] at h
      exact h.trans (by simpa using hn)
    · obtain ⟨c,hc⟩ := star_of_pairwise_intersecting_no_triangle hP hcard hmeet
        (fun a b c hab hbc hca ha hb hc => ht ⟨a,b,c,hab,hbc,hca,ha,hb,hc⟩)
      have h := card_le_card_of_injOn (fun A => A.erase c) (s := P) (t := (Icc 1 n).powersetCard 1) (by
        intro A hA
        refine mem_powersetCard.mpr ⟨?_,by rw [card_erase_of_mem (hc A hA),hcard A hA]⟩
        intro x hx
        exact mem_Icc.mpr (hF.1.1.1 A (hFsub hA) x (mem_erase.mp hx).2)) (by
        intro A hA B hB he
        change A.erase c = B.erase c at he
        rw [← insert_erase (hc A hA),← insert_erase (hc B hB),he])
      rw [card_powersetCard,Nat.choose_one_right,Nat.card_Icc] at h
      change P.card ≤ n
      omega
  · change P.card ≤ n
    simp [not_nonempty_iff_eq_empty.mp hP]

theorem ap_step_one_convex {A : Finset ℕ} {x y c : ℕ}
    (hA : APWithStep A 1) (hx : x ∈ A) (hy : y ∈ A) (hxc : x < c) (hcy : c < y) : c ∈ A := by
  obtain ⟨a,k,_,hr⟩ := hA
  obtain ⟨i,hi,hx'⟩ := (hr x).mp hx
  obtain ⟨j,hj,hy'⟩ := (hr y).mp hy
  simp only [mul_one] at *
  exact (hr c).mpr ⟨c-a,by omega,by omega⟩

private theorem step_one_rooted_cell {n c : ℕ} {F : Finset (Finset ℕ)} {A : Finset ℕ}
    (hF : Admissible n F) (hAF : A ∈ F) (hc : c ∈ A)
    (hlen : 3 ≤ A.card) (hA : APWithStep A 1) :
    A ∈ (rootedCells n c F 1).image (scaledRootedInterval c 1) := by
  obtain ⟨a,k,hk,hr⟩ := hA
  obtain ⟨i,hi,hci⟩ := (hr c).mp hc
  let p : ℕ × ℕ := (i,k-1-i)
  have he : A = (range k).image (fun j => a+j*1) := by
    ext x
    simp only [hr,mem_image,mem_range]
    exact exists_congr fun _ => and_congr_right fun _ => eq_comm
  have hcard : A.card ≤ k := by rw [he]; exact card_image_le.trans_eq (card_range _)
  have hap : scaledRootedInterval c 1 p = A := by
    rw [he]
    have hp : i+(k-1-i)+1 = k := by omega
    have ha : c-i = a := by simp only [mul_one] at hci; omega
    simp [scaledRootedInterval,p,hp,ha]
  have ha := (hF.1.1.1 A hAF a ((hr _).mpr ⟨0,hk,by simp⟩)).1
  have hb := (hF.1.1.1 A hAF (a+(k-1)*1) ((hr _).mpr ⟨k-1,by omega,rfl⟩)).2
  simp only [mul_one] at hb hci
  refine mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_range.mpr (by dsimp [p]; omega),mem_range.mpr (by dsimp [p]; omega)⟩,?_,?_,hap.symm ▸ hAF⟩,hap⟩
  · dsimp [p]
    omega
  · dsimp [p]
    omega

theorem actual_straddling_family_cover {n c : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F)
    (hstraddle : ∀ A ∈ apAvoiders F c, (∃ x ∈ A, x < c) ∧ ∃ y ∈ A, c < y) :
    F.card ≤ (nonAPAvoiders F c).card + (rootedMembers (crookedMembers F) c).card +
      (rootedCells n c F 1).card + (pairMembers F).card + (higherAPs n F).card := by
  classical
  let N := nonAPAvoiders F c
  let G := rootedMembers (crookedMembers F) c
  let T := (rootedCells n c F 1).image (scaledRootedInterval c 1)
  let P := pairMembers F
  let H := higherAPs n F
  have hcover : F ⊆ N∪G∪T∪P∪H := by
    intro A hA
    by_cases h₂ : A.card = 2
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hA,h₂⟩))
    have h₃ : 3 ≤ A.card := by have := rooted_card_ge_two hF hA; omega
    by_cases hap : NonemptyAP A
    · obtain ⟨a,d,k,hd,hk,h⟩ := hap
      have hstep : APWithStep A d := ⟨a,k,hk,h⟩
      by_cases he : d = 1
      · subst d
        have hc : c ∈ A := by
          by_cases hc : c ∈ A
          · exact hc
          obtain ⟨⟨x,hx,hxc⟩,y,hy,hcy⟩ := hstraddle A
            (mem_filter.mpr ⟨mem_filter.mpr ⟨hA,hc⟩,⟨a,1,k,hd,hk,h⟩⟩)
          exact ap_step_one_convex hstep hx hy hxc hcy
        exact mem_union_left _ (mem_union_left _ (mem_union_right _
          (step_one_rooted_cell hF hA hc h₃ hstep)))
      · have hk' : 1 < k := by
          have heq : A = (range k).image (fun j => a+j*d) := by
            ext t
            simp only [h,mem_image,mem_range]
            exact exists_congr fun _ => and_congr_right fun _ => eq_comm
          have hcard : A.card ≤ k := by rw [heq]; exact card_image_le.trans_eq (card_range _)
          omega
        have hd' := (hF.1.1.1 A hA (a+d) ((h _).mpr ⟨1,hk',by simp⟩)).2
        exact mem_union_right _ (mem_biUnion.mpr
          ⟨d,mem_Icc.mpr ⟨by omega,by omega⟩,mem_filter.mpr ⟨hA,hstep⟩⟩)
    · by_cases hc : c ∈ A
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
          (mem_filter.mpr ⟨mem_filter.mpr ⟨hA,hap⟩,hc⟩))))
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
          (mem_filter.mpr ⟨mem_filter.mpr ⟨hA,hc⟩,hap⟩))))
  have h₁ := (card_le_card hcover).trans (card_union_le _ H)
  have h₂ := card_union_le (N∪G∪T) P
  have h₃ := card_union_le (N∪G) T
  have h₄ := card_union_le N G
  have hT : T.card ≤ (rootedCells n c F 1).card := card_image_le
  change F.card ≤ N.card+G.card+(rootedCells n c F 1).card+P.card+H.card
  omega

theorem refined_step_at_least_three_from_actual_families {n c k : ℕ}
    {F : Finset (Finset ℕ)} {B : Finset ℕ}
    (hn : 1220000 ≤ n) (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hsize : n.choose 2+2 ≤ F.card) (hk : 3 ≤ k) (hB : APWithStep B k) (hBc : c ∉ B)
    (hstraddle : ∀ A ∈ apAvoiders F c, (∃ x ∈ A, x < c) ∧ ∃ y ∈ A, c < y)
    (hE : ∃ E : Finset (Finset ℕ), (E.card : ℝ) ≤ n*tailExceptions (Real.log n) ∧
      ∀ A ∈ rootedMembers (crookedMembers F) c, A ∉ E → hittingDefect A B c)
    (hcrooked : ((nonAPAvoiders F c).card : ℝ) ≤ 105*n) : False := by
  refine refined_step_at_least_three_from_family_cover (pairs := (pairMembers F).card)
    (higher := (higherAPs n F).card) hn hF hc hsize hk hB hBc hE ?_ hcrooked ?_ ?_
  · exact_mod_cast actual_straddling_family_cover hF hstraddle
  · exact_mod_cast (pair_member_count (by omega) hF)
  · exact higher_ap_member_count (by omega) hF

#print axioms pair_member_count
#print axioms actual_straddling_family_cover
#print axioms refined_step_at_least_three_from_actual_families

end Erdos272.Nonstarred
