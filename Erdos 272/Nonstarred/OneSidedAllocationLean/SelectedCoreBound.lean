import Nonstarred.OneSidedAllocationLean.IntersectingCorePairs

namespace Erdos272.Nonstarred

open Finset

theorem selected_core_step_count_capped {n d h L : ℕ} {F S : Finset (Finset ℕ)}
    (hF : Admissible n F) (hS : S ⊆ F) (hd : 0 < d) (hdn : d ≤ n) (hL : 0 < L)
    (P : Finset ℕ → Finset ℕ) (a k : Finset ℕ → ℕ)
    (hcore : ∀ A ∈ S, LongestAPCore A (P A))
    (hrep : ∀ A ∈ S, ∀ x, x ∈ P A ↔ ∃ i < k A, x = a A+i*d)
    (hclose : ∀ A ∈ S, (A \ P A).card ≤ h)
    (hout : ∀ A ∈ S, (A \ P A).Nonempty)
    (hlen : ∀ A ∈ S, L+h ≤ k A-1)
    (hlong : ∀ A ∈ S, 2*h+3 ≤ k A)
    {K : ℝ} (hK₀ : 0 ≤ K) (hK : ∀ A ∈ S, ((P A).card : ℝ) ≤ K) :
    (S.card : ℝ) ≤ min (4*(n : ℝ)) ((n : ℝ)^2/((L : ℝ)*d))+
      (2*(n : ℝ)/L)*K+(n : ℝ)*h/L := by
  classical
  let right := fun A => a A+(k A-1)*d
  let res := fun A => a A % d
  let b := (n*(n/d))/L
  let U := (n : ℝ)/L
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hP (A : Finset ℕ) (hA : A ∈ S) : P A ⊆ A := (hcore A hA).1
  have hap (A : Finset ℕ) (hA : A ∈ S) : APWithStep (P A) d :=
    ⟨a A,k A,by have := hlong A hA; omega,hrep A hA⟩
  have hright (A : Finset ℕ) (hA : A ∈ S) :
      right A ∈ P A ∧ ∀ x ∈ P A, x ≤ right A := by
    have hlen := hlong A hA
    refine ⟨(hrep A hA _).mpr ⟨k A-1,by omega,rfl⟩,?_⟩
    intro x hx
    obtain ⟨i,hi,he⟩ := (hrep A hA x).mp hx
    have hle := Nat.mul_le_mul_right d (show i ≤ k A-1 by omega)
    dsimp [right]
    omega
  have hmult (z : ℕ) (_ : z ∈ Icc 1 n) : ((outsideCoreAt S P z).card : ℝ) ≤ U := by
    let Z := outsideCoreAt S P z
    have hsub : Z ⊆ S := filter_subset _ _
    have h := selected_core_outside_multiplicity hF (hsub.trans hS) hd P a k
      (fun A hA => hcore A (hsub hA)) (fun A hA => hrep A (hsub hA))
      (fun A hA => hclose A (hsub hA)) (fun A hA => hlen A (hsub hA))
      (fun A hA => (mem_filter.mp hA).2)
    change (Z.card : ℝ) ≤ (n : ℝ)/L
    exact (le_div_iff₀ hL').mpr (by exact_mod_cast h)
  have hdepth (z : ℕ) : (insideCoreAt S P z).card ≤ 2*n := by
    let Z := insideCoreAt S P z
    have hsub : Z ⊆ S := filter_subset _ _
    exact selected_core_inside_depth (x := z) hF (hsub.trans hS) hd P a k
      (fun A hA => hcore A (hsub hA)) (fun A hA => hrep A (hsub hA))
      (fun A hA => hclose A (hsub hA)) (fun A hA => hout A (hsub hA))
      (fun A hA => hlong A (hsub hA)) (fun A hA => (mem_filter.mp hA).2)
  have hresb (A : Finset ℕ) (hA : A ∈ S) :
      (S.filter fun B => res A = res B).card ≤ b := by
    let Z := S.filter fun B => res A = res B
    have hsub : Z ⊆ S := filter_subset _ _
    have h := selected_core_residue_cardinality (r := res A) hF (hsub.trans hS) hd hdn P a k
      (fun B hB => hcore B (hsub hB)) (fun B hB => hrep B (hsub hB))
      (fun B hB => hclose B (hsub hB)) (fun B hB => hlen B (hsub hB))
      (fun B hB => hout B (hsub hB)) (fun B hB => (mem_filter.mp hB).2.symm)
    exact (Nat.le_div_iff_mul_le hL).mpr h
  have hres (A : Finset ℕ) (hA : A ∈ S) (B : Finset ℕ) (hB : B ∈ S)
      (hne : res A ≠ res B) : Disjoint (P A) (P B) := by
    rw [disjoint_left]
    intro z hzA hzB
    obtain ⟨i,_,hia⟩ := (hrep A hA z).mp hzA
    obtain ⟨j,_,hjb⟩ := (hrep B hB z).mp hzB
    have he := congrArg (fun t : ℕ => t % d) (hia.symm.trans hjb)
    exact hne (by simpa [Nat.add_mod,res] using he)
  have hcount := selected_core_cardinality_from_incidence hF hS P right res
    (show 0 ≤ U by positivity) hK₀ (Nat.cast_nonneg h)
    hP hK (fun A hA => by exact_mod_cast hclose A hA) hmult hd hap hright hdepth hresb hres
  have hbs : (b : ℝ) ≤ (n : ℝ)^2/((L : ℝ)*d) := by
    have h₁ : (b : ℝ)*(L : ℝ) ≤ (n : ℝ)*(n/d : ℕ) := by
      dsimp only [b]
      exact_mod_cast Nat.div_mul_le_self (n*(n/d)) L
    have h₂ : ((n/d : ℕ) : ℝ)*(d : ℝ) ≤ n := by exact_mod_cast Nat.div_mul_le_self n d
    apply (le_div_iff₀ (mul_pos hL' hd')).mpr
    have hs₁ := mul_le_mul_of_nonneg_right h₁ hd'.le
    have hs₂ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg n)
    nlinarith only [hs₁,hs₂]
  refine hcount.trans ?_
  have hm := min_le_min_left (4*(n : ℝ)) hbs
  dsimp [U] at *
  have he : (n : ℝ)/L*(2*K+h) =
      (2*(n : ℝ)/L)*K+(n : ℝ)*h/L := by ring
  rw [he]
  simpa only [add_assoc] using add_le_add_right hm ((2*(n : ℝ)/L)*K+(n : ℝ)*h/L)

theorem selected_core_step_count {n d h L : ℕ} {F S : Finset (Finset ℕ)}
    (hF : Admissible n F) (hS : S ⊆ F) (hd : 0 < d) (hdn : d ≤ n) (hL : 0 < L)
    (P : Finset ℕ → Finset ℕ) (a k : Finset ℕ → ℕ)
    (hcore : ∀ A ∈ S, LongestAPCore A (P A))
    (hrep : ∀ A ∈ S, ∀ x, x ∈ P A ↔ ∃ i < k A, x = a A+i*d)
    (hclose : ∀ A ∈ S, (A \ P A).card ≤ h)
    (hout : ∀ A ∈ S, (A \ P A).Nonempty)
    (hlen : ∀ A ∈ S, L+h ≤ k A-1)
    (hlong : ∀ A ∈ S, 2*h+3 ≤ k A) :
    (S.card : ℝ) ≤ min (4*(n : ℝ)) ((n : ℝ)^2/((L : ℝ)*d))+
      (2*(n : ℝ)/L)*((n : ℝ)/d+1)+(n : ℝ)*h/L := by
  let right := fun A => a A+(k A-1)*d
  let K := (n : ℝ)/d+1
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hright (A : Finset ℕ) (hA : A ∈ S) : right A ∈ P A :=
    (hrep A hA _).mpr ⟨k A-1,by have := hlong A hA; omega,rfl⟩
  have hK (A : Finset ℕ) (hA : A ∈ S) : ((P A).card : ℝ) ≤ K := by
    have hcard : (P A).card = k A := by
      have he : P A = (range (k A)).image (fun j => a A+j*d) := by
        ext x
        simp only [hrep A hA x,mem_image,mem_range]
        exact exists_congr fun _ => and_congr_right fun _ => eq_comm
      rw [he,card_image_of_injective,card_range]
      intro i j he
      exact (Nat.mul_left_inj hd.ne').mp (Nat.add_left_cancel he)
    have hlen' := hlong A hA
    have hhi := (hF.1.1.1 A (hS hA) _ ((hcore A hA).1 (hright A hA))).2
    have hnat : (k A-1)*d ≤ n := by dsimp [right] at hhi; omega
    have hle : (((k A-1 : ℕ) : ℝ)*(d : ℝ)) ≤ n := by exact_mod_cast hnat
    rw [Nat.cast_sub (by omega : 1 ≤ k A),Nat.cast_one] at hle
    have hc := (le_div_iff₀ hd').mpr hle
    rw [hcard]
    change (k A : ℝ) ≤ (n : ℝ)/d+1
    linarith only [hc]
  exact selected_core_step_count_capped hF hS hd hdn hL P a k hcore hrep hclose hout hlen hlong
    (by positivity) hK

#print axioms selected_core_step_count

end Erdos272.Nonstarred
