import Nonstarred.OneSidedAssemblyLean.PrimeReciprocal
import Nonstarred.OneSidedAssemblyLean.ExceptionOwners
import Nonstarred.OneSidedAssemblyLean.MixedAvoiderActual

namespace Erdos272.Nonstarred

open Finset

private theorem exception_slot_log_bound {n c t : ℕ} (ht : 120 ≤ t) (hc : c ∈ Icc 1 n) :
    ((exceptionSlots n c t).card : ℝ) ≤
      (n : ℝ)*((82/100+(4/15)*Real.log t)^2/2+2*Real.log n) := by
  classical
  have hE : ((exceptionSlots n c t).card : ℝ) ≤
      (divisibleExceptionSlots n c).card+(primeExceptionSlots n c t).card := by
    exact_mod_cast card_union_le (divisibleExceptionSlots n c) (primeExceptionSlots n c t)
  have hdiv := divisible_exception_slots_bound hc
  have hprime := prime_exception_slots_bound (t := t) hc
  have hH := harmonic_le_one_add_log n
  have hd' : ((divisibleExceptionSlots n c).card : ℝ) ≤ 2*(n : ℝ)*Real.log n := by
    push_cast at hdiv
    have hh := mul_le_mul_of_nonneg_left (show (harmonic n : ℝ)-1 ≤ Real.log n by linarith only [hH])
      (show 0 ≤ 2*(n : ℝ) by positivity)
    exact hdiv.trans hh
  have hsum := prime_reciprocal_log_bound ht
  have hsquare := mul_le_mul hsum hsum
    (show 0 ≤ ∑ p ∈ primeSteps t, (1 : ℝ)/(p : ℝ) by positivity)
    (by
      have hlog := Real.log_nonneg (show 1 ≤ (t : ℝ) by exact_mod_cast (show 1 ≤ t by omega))
      linarith)
  have hpr' := mul_le_mul_of_nonneg_left hsquare (show 0 ≤ (n : ℝ)/2 by positivity)
  nlinarith only [hE,hd',hprime,hpr']

theorem private_exception_owners_bound {n c t : ℕ} {F E : Finset (Finset ℕ)}
    (ht : 120 ≤ t) (hF : Admissible n F) (hc : c ∈ Icc 1 n) (hEF : E ⊆ F)
    (hex : ∀ A, ∃ p : ℕ × ℕ, A ∈ E →
      RootPairDefect A c p.1 p.2 ∧ ExceptionalPairShape n c t {p.1,p.2}) :
    (E.card : ℝ) ≤ (n : ℝ)*((82/100+(4/15)*Real.log t)^2/2+2*Real.log n) := by
  classical
  choose p hp using hex
  let f := fun A => ({(p A).1,(p A).2} : Finset ℕ)
  have hcard : E.card ≤ (exceptionSlots n c t).card := by
    apply card_le_card_of_injOn f
    · intro A hA
      exact exceptional_shape_mem_slots hc (hp A hA).2
    · intro A hA D hD he
      change f A = f D at he
      apply root_pair_defect_private hF.1.1 (hEF hA) (hEF hD) (hp A hA).1
      change insert c (f A) ⊆ D
      rw [he]
      exact root_pair_defect_subset (hp D hD).1
  exact (show (E.card : ℝ) ≤ (exceptionSlots n c t).card by exact_mod_cast hcard).trans
    (exception_slot_log_bound ht hc)

theorem bounded_all_exceptional_owners {n c t : ℕ} {F S : Finset (Finset ℕ)}
    (ht : 120 ≤ t) (hF : Admissible n F) (hc : c ∈ Icc 1 n) (hSF : S ⊆ F) :
    (let E := @Finset.filter _ (fun A => ∃ x y, RootPairDefect A c x y ∧
        ExceptionalPairShape n c t {x,y}) (Classical.decPred _) S
     (E.card : ℝ) ≤ (n : ℝ)*((82/100+(4/15)*Real.log t)^2/2+2*Real.log n)) := by
  classical
  dsimp only
  apply private_exception_owners_bound ht hF hc ((filter_subset _ _).trans hSF)
  intro A
  by_cases hA : ∃ x y, RootPairDefect A c x y ∧ ExceptionalPairShape n c t {x,y}
  · obtain ⟨x,y,hxy,hshape⟩ := hA
    exact ⟨(x,y),fun _ => ⟨hxy,hshape⟩⟩
  · exact ⟨(0,0),fun h => (hA (mem_filter.mp h).2).elim⟩

theorem bounded_hitting_exceptions_for_small_members {n c t : ℕ} {F S : Finset (Finset ℕ)}
    {B : Finset ℕ} (ht : 120 ≤ t) (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hBF : B ∈ F) (hBc : c ∉ B)
    (hS : S ⊆ rootedMembers (crookedMembers F) c)
    (hsmall : ∀ A ∈ S, A.card ≤ t) :
    ∃ E : Finset (Finset ℕ), E ⊆ S ∧
      (E.card : ℝ) ≤ (n : ℝ)*((82/100+(4/15)*Real.log t)^2/2+2*Real.log n) ∧
        ∀ A ∈ S, A ∉ E → hittingDefect A B c := by
  classical
  let E := S.filter fun A => ¬ hittingDefect A B c
  have hex A : ∃ p : ℕ × ℕ, A ∈ E →
      RootPairDefect A c p.1 p.2 ∧ ExceptionalPairShape n c t {p.1,p.2} := by
    by_cases hA : A ∈ E
    · obtain ⟨hAS,hbad⟩ := mem_filter.mp hA
      obtain ⟨hAn,hcA⟩ := mem_filter.mp (hS hAS)
      obtain ⟨hAF,hNA⟩ := mem_filter.mp hAn
      obtain ⟨b,hb⟩ := admissible_pair_meets hF hAF hBF
      obtain ⟨hbA,hbB⟩ := mem_inter.mp hb
      have hbc : b ≠ c := fun h => hBc (h ▸ hbB)
      have hno : ¬ hittingDefect A {b} c := by
        rintro ⟨x,y,z,hd,hh,u,hu⟩
        obtain ⟨huT,huB⟩ := mem_inter.mp hu
        apply hbad
        exact ⟨x,y,z,hd,hh,u,mem_inter.mpr ⟨huT,(mem_singleton.mp huB).symm ▸ hbB⟩⟩
      obtain ⟨x,y,hd,hs⟩ := exception_owner_has_shape
        (fun x hx => mem_Icc.mpr (hF.1.1.1 A hAF x hx)) hNA hcA hbA hbc (hsmall A hAS) hno
      exact ⟨(x,y),fun _ => ⟨hd,hs⟩⟩
    · exact ⟨(0,0),fun h => (hA h).elim⟩
  refine ⟨E,filter_subset _ _,private_exception_owners_bound ht hF hc ?_ hex,?_⟩
  · intro A hA
    exact (mem_filter.mp (mem_filter.mp (hS (mem_filter.mp hA).1)).1).1
  · intro A hA h
    by_contra hn
    exact h (mem_filter.mpr ⟨hA,hn⟩)

theorem actual_center_exceptions {n c : ℕ} {F : Finset (Finset ℕ)}
    (hn : 1220000 ≤ n) (hF : Admissible n F) (hc : c ∈ Icc 1 n) :
    CenterExceptions n c F := by
  classical
  intro B hB hBc
  obtain ⟨E,_,hcard,hE⟩ := bounded_hitting_exceptions_for_small_members
    (t := n) (S := rootedMembers (crookedMembers F) c) (by omega) hF hc hB hBc
    (fun _ h => h) (by
      intro A hA
      have hAF := (mem_filter.mp (mem_filter.mp hA).1).1
      have hsub : A ⊆ Icc 1 n := fun x hx => mem_Icc.mpr (hF.1.1.1 A hAF x hx)
      simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card hsub)
  exact ⟨E,by simpa only [tailExceptions] using hcard,hE⟩

#print axioms bounded_all_exceptional_owners
#print axioms actual_center_exceptions

end Erdos272.Nonstarred
