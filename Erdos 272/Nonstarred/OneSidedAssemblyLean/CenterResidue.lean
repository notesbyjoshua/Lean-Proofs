import Nonstarred.OneSidedAllocationLean.SelectedCoreBound
import Nonstarred.OneSidedAssemblyLean.APCatalogue

namespace Erdos272.Nonstarred

open Finset

theorem shallow_same_residue_bound {n d L h r : ℕ}
    {F S : Finset (Finset ℕ)} (hF : Admissible n F) (hS : S ⊆ F)
    (hd : 0 < d) (hdn : d ≤ n)
    (P : Finset ℕ → Finset ℕ) (a k : Finset ℕ → ℕ)
    (hcore : ∀ A ∈ S, LongestAPCore A (P A))
    (hrep : ∀ A ∈ S, ∀ x, x ∈ P A ↔ ∃ i < k A, x = a A+i*d)
    (hclose : ∀ A ∈ S, (A \ P A).card ≤ h)
    (hlen : ∀ A ∈ S, L+h ≤ k A-1)
    (hlong : ∀ A ∈ S, 2*h+3 ≤ k A)
    (hout : ∀ A ∈ S, (A \ P A).Nonempty)
    (hr : ∀ A ∈ S, a A % d = r)
    (hoff : ∀ A ∈ S, ∀ x ∈ A \ P A, x % d ≠ r) :
    S.card*L ≤ 2*n*L+h*(n/d) := by
  classical
  by_cases hne : S.Nonempty
  · let right := fun A => a A+(k A-1)*d
    obtain ⟨U,hU,hmin⟩ := exists_min_image S right hne
    let x := right U
    let I := insideCoreAt S P x
    let O := U \ P U
    let V := fun z => outsideCoreAt S P z
    have hrP (A : Finset ℕ) (hA : A ∈ S) {z : ℕ} (hz : z ∈ P A) : z % d = r := by
      obtain ⟨i,_,rfl⟩ := (hrep A hA _).mp hz
      simpa [Nat.add_mod] using hr A hA
    have hright (A : Finset ℕ) (hA : A ∈ S) :
        right A ∈ P A ∧ ∀ z ∈ P A, z ≤ right A := by
      have hh := hlong A hA
      refine ⟨(hrep A hA _).mpr ⟨k A-1,by omega,rfl⟩,?_⟩
      intro z hz
      obtain ⟨i,hi,rfl⟩ := (hrep A hA _).mp hz
      have hle := Nat.mul_le_mul_right d (show i ≤ k A-1 by omega)
      dsimp [right]
      omega
    have hcover : S ⊆ I ∪ O.biUnion V := by
      intro A hA
      by_cases hx : x ∈ P A
      · exact mem_union_left _ (mem_filter.mpr ⟨hA,hx⟩)
      · obtain ⟨z,hz⟩ := admissible_pair_meets hF (hS hU) (hS hA)
        obtain ⟨hzU,hzA⟩ := mem_inter.mp hz
        have hzBoth : ¬ (z ∈ P U ∧ z ∈ P A) := by
          rintro ⟨hz₁,hz₂⟩
          have hm : x ≡ z [MOD d] :=
            (hrP U hU (hright U hU).1).trans (hrP U hU hz₁).symm
          have hv := offset_dvd_iff_modEq.mpr hm
          have ha : APWithStep (P A) d := ⟨a A,k A,by have := hlong A hA; omega,hrep A hA⟩
          exact hx (rooted_ap_covers_right_gcd_pair hd ha hz₂
            ⟨right A,(hright A hA).1,hmin A hA⟩ ((hright U hU).2 _ hz₁) le_rfl
            (Nat.dvd_gcd hv hv) (by simp [x]))
        have hoU : z ∈ O := mem_sdiff.mpr ⟨hzU,fun hzP =>
          hoff A hA z (mem_sdiff.mpr ⟨hzA,fun hzQ => hzBoth ⟨hzP,hzQ⟩⟩) (hrP U hU hzP)⟩
        have hoA : z ∈ A \ P A := mem_sdiff.mpr
          ⟨hzA,fun hzP => hoff U hU z hoU (hrP A hA hzP)⟩
        exact mem_union_right _ (mem_biUnion.mpr ⟨z,hoU,mem_filter.mpr ⟨hA,hoA⟩⟩)
    have hi : I.card ≤ 2*n := by
      have hiS : I ⊆ S := filter_subset _ _
      exact selected_core_inside_depth (x := x) hF (hiS.trans hS) hd P a k
        (fun A hA => hcore A (hiS hA)) (fun A hA => hrep A (hiS hA))
        (fun A hA => hclose A (hiS hA)) (fun A hA => hout A (hiS hA))
        (fun A hA => hlong A (hiS hA)) (fun _ hA => (mem_filter.mp hA).2)
    have hv (z : ℕ) : (V z).card*L ≤ n/d := by
      have hvS : V z ⊆ S := filter_subset _ _
      exact selected_core_outside_multiplicity_in_residue hF (hvS.trans hS) hd hdn P a k
        (fun A hA => hcore A (hvS hA)) (fun A hA => hrep A (hvS hA))
        (fun A hA => hclose A (hvS hA)) (fun A hA => hlen A (hvS hA))
        (fun _ hA => (mem_filter.mp hA).2) (fun A hA => hr A (hvS hA))
    have hcount : S.card ≤ I.card+∑ z ∈ O, (V z).card :=
      (card_le_card hcover).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
    have hs := Nat.mul_le_mul_right L hcount
    rw [Nat.add_mul,Finset.sum_mul] at hs
    have hvsum := sum_le_sum (fun z (_ : z ∈ O) => hv z)
    rw [sum_const,nsmul_eq_mul] at hvsum
    exact hs.trans (Nat.add_le_add (Nat.mul_le_mul_right L hi)
      (hvsum.trans (Nat.mul_le_mul_right _ (hclose U hU))))
  · simp [not_nonempty_iff_eq_empty.mp hne]

theorem shallow_core_step_bound {n d h L : ℕ} {F S : Finset (Finset ℕ)}
    (hF : Admissible n F) (hS : S ⊆ F) (hd : 0 < d) (hdn : d ≤ n) (hL : 0 < L)
    (P : Finset ℕ → Finset ℕ) (a k : Finset ℕ → ℕ)
    (hcore : ∀ A ∈ S, LongestAPCore A (P A))
    (hrep : ∀ A ∈ S, ∀ x, x ∈ P A ↔ ∃ i < k A, x = a A+i*d)
    (hclose : ∀ A ∈ S, (A \ P A).card ≤ h)
    (hout : ∀ A ∈ S, (A \ P A).Nonempty)
    (hlen : ∀ A ∈ S, L+h ≤ k A-1)
    (hlong : ∀ A ∈ S, 2*h+3 ≤ k A)
    (hoff : ∀ A ∈ S, ∀ z ∈ A \ P A, z % d ≠ a A % d)
    {K : ℝ} (hK₀ : 0 ≤ K) (hK : ∀ A ∈ S, ((P A).card : ℝ) ≤ K) :
    (S.card : ℝ) ≤ min (2*(n : ℝ)) ((n : ℝ)^2/((L : ℝ)*d))+(h : ℝ)*n/((L : ℝ)*d)+
      (2*(n : ℝ)/L)*K+(n : ℝ)*h/L := by
  classical
  let right := fun A => a A+(k A-1)*d
  let res := fun A => a A % d
  let b := 2*n+h*(n/d)/L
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
    have hrZ (B : Finset ℕ) (hB : B ∈ Z) : a B % d = res A :=
      (mem_filter.mp hB).2.symm
    have hresCount := shallow_same_residue_bound hF (hsub.trans hS) hd hdn P a k
      (fun B hB => hcore B (hsub hB)) (fun B hB => hrep B (hsub hB))
      (fun B hB => hclose B (hsub hB)) (fun B hB => hlen B (hsub hB))
      (fun B hB => hlong B (hsub hB)) (fun B hB => hout B (hsub hB)) hrZ
      (fun B hB z hz => by rw [← hrZ B hB]; exact hoff B (hsub hB) z hz)
    have h' : Z.card*L ≤ (2*n+h*(n/d)/L)*L := by
      by_contra! hh
      have hp : 2*n+h*(n/d)/L+1 ≤ Z.card := by
        by_contra! he
        exact (not_le_of_gt hh) (Nat.mul_le_mul_right L (by omega))
      have ht := Nat.mul_le_mul_right L hp
      have hs := Nat.mod_add_div (h*(n/d)) L
      have hm := Nat.mod_lt (h*(n/d)) hL
      simp only [Nat.add_mul, Nat.one_mul] at ht
      rw [Nat.mul_comm L (h*(n/d)/L)] at hs
      omega
    exact Nat.le_of_mul_le_mul_right h' hL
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
  have hbs : (b : ℝ) ≤ 2*(n : ℝ)+(h : ℝ)*n/((L : ℝ)*d) := by
    have h₁ : ((h*(n/d)/L : ℕ) : ℝ)*(L : ℝ) ≤ (h : ℝ)*(n/d : ℕ) := by
      exact_mod_cast Nat.div_mul_le_self (h*(n/d)) L
    have h₂ : ((n/d : ℕ) : ℝ)*(d : ℝ) ≤ n := by exact_mod_cast Nat.div_mul_le_self n d
    have h₃ := mul_le_mul_of_nonneg_right h₁ hd'.le
    have h₄ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (h : ℝ) by positivity)
    have h₅ : ((h*(n/d)/L : ℕ) : ℝ) ≤ (h : ℝ)*n/((L : ℝ)*d) := by
      apply (le_div_iff₀ (mul_pos hL' hd')).mpr
      nlinarith only [h₃,h₄]
    dsimp [b]
    push_cast
    linarith only [h₅]
  have hgeneral := selected_core_step_count_capped hF hS hd hdn hL P a k
    hcore hrep hclose hout hlen hlong hK₀ hK
  have hfirst := (hcount.trans (add_le_add_right (min_le_right _ _) _)).trans
    (add_le_add_right hbs _)
  have hsecond := hgeneral.trans (add_le_add_right
    (add_le_add_right (min_le_right _ _) _) _)
  rcases le_total (2*(n : ℝ)) ((n : ℝ)^2/((L : ℝ)*d)) with he | he
  · rw [min_eq_left he]
    dsimp [U] at hfirst
    linarith only [hfirst,show (n : ℝ)/L*(2*K+h) =
      (2*(n : ℝ)/L)*K+(n : ℝ)*h/L by ring]
  · rw [min_eq_right he]
    have hp : 0 ≤ (h : ℝ)*n/((L : ℝ)*d) := by positivity
    linarith only [hsecond,hp]

#print axioms shallow_same_residue_bound
#print axioms shallow_core_step_bound

end Erdos272.Nonstarred
