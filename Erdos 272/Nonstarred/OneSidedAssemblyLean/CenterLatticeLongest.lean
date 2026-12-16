import Nonstarred.OneSidedAssemblyLean.ExceptionShapes
import Nonstarred.OneSidedAllocationLean.LongestCore

namespace Erdos272.Nonstarred

open Finset

theorem lattice_core_is_longest {A P : Finset ℕ} {c d h : ℕ}
    (hP : P = A.filter (fun z => z % d = c % d))
    (hAP : NonemptyAP P) (hdeep : 2*h+3 ≤ P.card) (hclose : (A \ P).card ≤ h) :
    LongestAPCore A P := by
  classical
  refine ⟨by rw [hP]; exact filter_subset _ _,hAP,?_⟩
  intro Q hQA hQ
  by_cases hmeet : (Q ∩ P).Nonempty
  · obtain ⟨z,hz⟩ := hmeet
    obtain ⟨hzQ,hzP⟩ := mem_inter.mp hz
    obtain ⟨a,e,k,he,hk,hrep⟩ := hQ
    let f := fun i : ℕ => a+i*e
    have hmate {i j : ℕ} (hij : i ≤ j) (hi : f i % d = c % d)
        (hj : f j % d = c % d) : d ∣ (j-i)*e := by
      have hmod : f j ≡ f i [MOD d] := hj.trans hi.symm
      have hle := Nat.mul_le_mul_right e hij
      have hEq : offsetMagnitude (f i) (f j) = (j-i)*e := by
        rw [Nat.sub_mul]
        dsimp [offsetMagnitude,f]
        omega
      rw [← hEq]
      exact offset_dvd_iff_modEq.mpr hmod
    by_cases hdiv : d ∣ e
    · have hl (i : ℕ) : f i % d = a % d := by
        dsimp [f]
        rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdiv i),add_zero,
          Nat.mod_mod]
      obtain ⟨i,_,heq⟩ := (hrep z).mp hzQ
      have hzc : f i % d = c % d := by
        change (a+i*e) % d = c % d
        have hzP' : z ∈ A.filter (fun z => z % d = c % d) := hP ▸ hzP
        rw [← heq]
        exact (mem_filter.mp hzP').2
      apply card_le_card
      intro y hy
      obtain ⟨j,_,rfl⟩ := (hrep y).mp hy
      rw [hP]
      exact mem_filter.mpr ⟨hQA hy,(hl j).trans ((hl i).symm.trans hzc)⟩
    · let I := (range k).filter fun i => f i ∈ P
      let J := (range k).filter fun i => f i ∉ P
      have hinj : Function.Injective f := by
        intro i j hij
        exact (Nat.mul_left_inj he.ne').mp (Nat.add_left_cancel hij)
      have hJ : J.card ≤ (A \ P).card := by
        apply card_le_card_of_injOn f
        · intro i hi
          obtain ⟨hir,hiP⟩ := mem_filter.mp hi
          exact mem_sdiff.mpr ⟨hQA ((hrep _).mpr ⟨i,mem_range.mp hir,rfl⟩),hiP⟩
        · exact hinj.injOn
      have hI : I.card ≤ J.card+1 := by
        have hc : (I.erase (k-1)).card ≤ J.card := by
          apply card_le_card_of_injOn (fun i : ℕ => i+1)
          · intro i hi
            obtain ⟨hne,hiI⟩ := mem_erase.mp hi
            obtain ⟨hir,hiP⟩ := mem_filter.mp hiI
            have hiK := mem_range.mp hir
            refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
            intro hjP
            have hi' := (mem_filter.mp (hP ▸ hiP)).2
            have hj' := (mem_filter.mp (hP ▸ hjP)).2
            exact hdiv (by simpa using hmate (show i ≤ i+1 by omega) hi' hj')
          · intro i _ j _ heq
            change i+1 = j+1 at heq
            omega
        by_cases hkI : k-1 ∈ I
        · rw [card_erase_of_mem hkI] at hc
          omega
        · rw [erase_eq_of_not_mem hkI] at hc
          omega
      have hQk : Q.card = k := by
        have heq : Q = (range k).image f := by
          ext y
          simp only [hrep,mem_image,mem_range,f]
          exact exists_congr fun _ => and_congr_right fun _ => eq_comm
        rw [heq,card_image_of_injective _ hinj,card_range]
      have hIJ : I.card+J.card = k := by
        simpa only [I,J,card_range] using
          (filter_card_add_filter_neg_card_eq_card (s := range k) (fun i => f i ∈ P))
      omega
  · have hsub : Q ⊆ A \ P := by
      intro y hy
      exact mem_sdiff.mpr ⟨hQA hy,fun hp => hmeet ⟨y,mem_inter.mpr ⟨hy,hp⟩⟩⟩
    have hh := (card_le_card hsub).trans hclose
    omega

#print axioms lattice_core_is_longest

end Erdos272.Nonstarred
