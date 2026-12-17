import Nonstarred.RefinedTailLean.EndpointCount
import Mathlib.Tactic
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds

namespace Erdos272.Nonstarred.Cutoff820

open Finset

private def endpointSlots (L R : ℕ) : Finset (ℕ × ℕ) :=
  (range (L+1) ×ˢ range (R+1)).filter (fun p => 2 ≤ p.1+p.2)

private theorem endpointSlots_bound (L R : ℕ) (hsize : 2 ≤ L+R) :
    (endpointSlots L R).card + 3 ≤ (L+R+2)^2/4 := by
  have he (a b : ℕ) : (a+1)*(b+1) ≤ (a+b+2)^2/4 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    nlinarith only [sq_nonneg ((a : ℤ)-b)]
  by_cases hL : L = 0
  · subst L
    have hs : (endpointSlots 0 R).card ≤ R-1 := by
      refine (card_le_card_of_injOn Prod.snd (t := Ico 2 (R+1)) ?_ ?_).trans ?_
      · rintro ⟨i,j⟩ hj
        obtain ⟨hm,hij⟩ := mem_filter.mp hj
        obtain ⟨hi,hj⟩ := mem_product.mp hm
        have hi' := mem_range.mp hi
        have h0 : i = 0 := by omega
        exact mem_Ico.mpr ⟨by simpa [h0] using hij,mem_range.mp hj⟩
      · rintro ⟨i,j⟩ hi ⟨k,l⟩ hk h
        have hi' := mem_range.mp (mem_product.mp (mem_filter.mp hi).1).1
        have hk' := mem_range.mp (mem_product.mp (mem_filter.mp hk).1).1
        change j = l at h
        have hik : i = k := by omega
        simp [hik,h]
      · rw [Nat.card_Ico]
        omega
    have hR : 2 ≤ R := by omega
    refine (Nat.add_le_add_right hs 3).trans ?_
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    have h : R-1+3 = R+2 := by omega
    rw [h,Nat.zero_add,pow_two]
    exact Nat.mul_le_mul_left _ (by omega)
  by_cases hR : R = 0
  · subst R
    have hs : (endpointSlots L 0).card ≤ L-1 := by
      refine (card_le_card_of_injOn Prod.fst (t := Ico 2 (L+1)) ?_ ?_).trans ?_
      · rintro ⟨i,j⟩ hj
        obtain ⟨hm,hij⟩ := mem_filter.mp hj
        obtain ⟨hi,hj⟩ := mem_product.mp hm
        have hj' := mem_range.mp hj
        have h0 : j = 0 := by omega
        exact mem_Ico.mpr ⟨by simpa [h0] using hij,mem_range.mp hi⟩
      · rintro ⟨i,j⟩ hi ⟨k,l⟩ hk h
        have hj' := mem_range.mp (mem_product.mp (mem_filter.mp hi).1).2
        have hl' := mem_range.mp (mem_product.mp (mem_filter.mp hk).1).2
        change i = k at h
        have hjl : j = l := by omega
        simp [h,hjl]
      · rw [Nat.card_Ico]
        omega
    have hL : 2 ≤ L := by omega
    refine (Nat.add_le_add_right hs 3).trans ?_
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    have h : L-1+3 = L+2 := by omega
    rw [h,Nat.add_zero,pow_two]
    exact Nat.mul_le_mul_left _ (by omega)
  let B : Finset (ℕ × ℕ) := {(0,0),(1,0),(0,1)}
  have hB : B ⊆ range (L+1) ×ˢ range (R+1) := by
    intro p hp
    simp only [B,mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> simp [mem_range] <;> omega
  have hdis : Disjoint (endpointSlots L R) B := by
    rw [disjoint_left]
    intro p hp hB
    have h := (mem_filter.mp hp).2
    simp only [B,mem_insert,mem_singleton] at hB
    rcases hB with rfl | rfl | rfl <;> omega
  have hsub : endpointSlots L R ⊆ range (L+1) ×ˢ range (R+1) := filter_subset _ _
  have hc := card_le_card (union_subset hsub hB)
  rw [card_union_of_disjoint hdis,show B.card = 3 by decide,card_product,card_range,card_range] at hc
  exact hc.trans (he L R)

private theorem progression_card {A : Finset ℕ} {a d k : ℕ} (hd : 0 < d)
    (h : ∀ x, x ∈ A ↔ ∃ i < k, x = a+i*d) : A.card = k := by
  have he : (range k).image (fun i => a+i*d) = A := by
    ext x
    simp only [h,mem_image,mem_range]
    exact exists_congr (fun _ => and_congr_right (fun _ => eq_comm))
  rw [← he,card_image_of_injective,card_range]
  intro i j h
  exact (Nat.mul_left_inj hd.ne').mp (Nat.add_left_cancel h)

def genuineStock (n : ℕ) : ℕ :=
  ∑ d ∈ Icc 1 ((n-1)/2), (((n-1)/d+2)^2/4-3)

theorem fixed_step_genuine_stock {n d : ℕ} {F S : Finset (Finset ℕ)}
    (hF : Admissible n F) (hSF : S ⊆ F) (hd : 0 < d)
    (hS : ∀ A ∈ S, 3 ≤ A.card ∧ APWithStep A d) :
    S.card ≤ ((n-1)/d+2)^2/4-3 := by
  classical
  by_cases hn : S.Nonempty
  · have existsRep A : ∃ a k : ℕ, A ∈ S →
        0 < k ∧ ∀ x, x ∈ A ↔ ∃ i < k, x = a+i*d := by
      by_cases hA : A ∈ S
      · obtain ⟨a,k,hk,hr⟩ := (hS A hA).2
        exact ⟨a,k,fun _ => ⟨hk,hr⟩⟩
      · exact ⟨0,0,fun h => (hA h).elim⟩
    choose a k hrep using existsRep
    obtain ⟨D,hD,hmax⟩ := exists_max_image S a hn
    let c := a D
    have hcD : c ∈ D := ((hrep D hD).2 _).mpr ⟨0,(hrep D hD).1,by simp [c]⟩
    have hc A (hA : A ∈ S) : c ∈ A := by
      by_cases he : A = D
      · exact he.symm ▸ hcD
      obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr (nonemptyAP_ne_empty
        (hF.1.1.2 A (hSF hA) D (hSF hD) he))
      obtain ⟨hxA,hxD⟩ := mem_inter.mp hx
      obtain ⟨i,hi,hxi⟩ := ((hrep A hA).2 _).mp hxA
      obtain ⟨j,_,hxj⟩ := ((hrep D hD).2 _).mp hxD
      have hle : a A ≤ c := hmax A hA
      have hji : j ≤ i := by
        by_contra! hj
        have hmul := Nat.mul_lt_mul_of_pos_right hj hd
        dsimp [c] at hle
        omega
      refine ((hrep A hA).2 _).mpr ⟨i-j,by omega,?_⟩
      rw [Nat.sub_mul]
      dsimp [c]
      omega
    have index A : ∃ i : ℕ, A ∈ S → i < k A ∧ c = a A+i*d := by
      by_cases hA : A ∈ S
      · obtain ⟨i,hi,he⟩ := ((hrep A hA).2 _).mp (hc A hA)
        exact ⟨i,fun _ => ⟨hi,he⟩⟩
      · exact ⟨0,fun h => (hA h).elim⟩
    choose i hi using index
    let L := (c-1)/d
    let R := (n-c)/d
    have hck := hF.1.1.1 D (hSF hD) c hcD
    have hsize A (hA : A ∈ S) : 3 ≤ k A := by
      have h := (hS A hA).1
      rwa [progression_card hd (hrep A hA).2] at h
    have hpair A (hA : A ∈ S) : (i A,k A-1-i A) ∈ endpointSlots L R := by
      have hstart : a A ∈ A := ((hrep A hA).2 _).mpr ⟨0,(hrep A hA).1,by simp⟩
      have hend : a A+(k A-1)*d ∈ A :=
        ((hrep A hA).2 _).mpr ⟨k A-1,by have := hsize A hA; omega,rfl⟩
      have hl := (hF.1.1.1 A (hSF hA) _ hstart).1
      have hr := (hF.1.1.1 A (hSF hA) _ hend).2
      obtain ⟨hic,hic'⟩ := hi A hA
      apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),
        mem_range.mpr (Nat.lt_succ_of_le ?_)⟩,?_⟩
      · change i A ≤ L
        exact (Nat.le_div_iff_mul_le hd).mpr (by omega)
      · change k A-1-i A ≤ R
        apply (Nat.le_div_iff_mul_le hd).mpr
        rw [Nat.sub_mul]
        omega
      · change 2 ≤ i A + (k A-1-i A)
        have := hsize A hA
        omega
    have hcount : S.card ≤ (endpointSlots L R).card := by
      apply card_le_card_of_injOn (fun A => (i A,k A-1-i A)) hpair
      intro A hA B hB he
      have hidx : i A = i B := congrArg Prod.fst he
      have hend : k A-1-i A = k B-1-i B := congrArg Prod.snd he
      obtain ⟨hiA,hcA⟩ := hi A hA
      obtain ⟨hiB,hcB⟩ := hi B hB
      have hk : k A = k B := by omega
      have ha : a A = a B := by rw [hidx] at hcA; omega
      ext x
      rw [(hrep A hA).2,(hrep B hB).2,ha,hk]
    have hLR : 2 ≤ L+R := by
      obtain ⟨hrect,hcount⟩ := mem_filter.mp (hpair D hD)
      obtain ⟨hl,hr⟩ := mem_product.mp hrect
      have hl' := mem_range.mp hl
      have hr' := mem_range.mp hr
      omega
    have hsum : L+R ≤ (n-1)/d := by
      apply (Nat.le_div_iff_mul_le hd).mpr
      have hl : L*d ≤ c-1 := Nat.div_mul_le_self _ _
      have hr : R*d ≤ n-c := Nat.div_mul_le_self _ _
      rw [Nat.add_mul]
      omega
    have hm : (L+R+2)^2/4 ≤ ((n-1)/d+2)^2/4 :=
      Nat.div_le_div_right (Nat.pow_le_pow_left (by omega) 2)
    have hb := (endpointSlots_bound L R hLR).trans hm
    omega
  · simp [not_nonempty_iff_eq_empty.mp hn]

theorem genuine_ap_stock_bound {n : ℕ} {F S : Finset (Finset ℕ)}
    (hF : Admissible n F) (hSF : S ⊆ F)
    (hS : ∀ A ∈ S, 3 ≤ A.card ∧ NonemptyAP A) :
    S.card ≤ genuineStock n := by
  classical
  have existsStep A : ∃ d : ℕ, A ∈ S →
      d ∈ Icc 1 ((n-1)/2) ∧ APWithStep A d := by
    by_cases hA : A ∈ S
    · obtain ⟨a,d,k,hd,hk,hr⟩ := (hS A hA).2
      have hka := progression_card hd hr
      have hstart := (hF.1.1.1 A (hSF hA) a ((hr a).mpr ⟨0,hk,by simp⟩)).1
      have hend := (hF.1.1.1 A (hSF hA) _ ((hr _).mpr ⟨k-1,by omega,rfl⟩)).2
      have hmul := Nat.mul_le_mul_right d (show 2 ≤ k-1 by have := (hS A hA).1; omega)
      exact ⟨d,fun _ => ⟨mem_Icc.mpr ⟨hd,(Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega)⟩,
        a,k,hk,hr⟩⟩
    · exact ⟨0,fun h => (hA h).elim⟩
  choose d hd using existsStep
  have hpartition : S.card = ∑ j ∈ Icc 1 ((n-1)/2), (S.filter (fun A => d A = j)).card := by
    simp only [card_eq_sum_ones]
    exact (sum_fiberwise_of_maps_to (fun A hA => (hd A hA).1) (fun _ => 1)).symm
  rw [genuineStock,hpartition]
  apply sum_le_sum
  intro j hj
  apply fixed_step_genuine_stock hF ((filter_subset _ _).trans hSF) (mem_Icc.mp hj).1
  intro A hA
  obtain ⟨hAS,he⟩ := mem_filter.mp hA
  exact ⟨(hS A hAS).1,he ▸ (hd A hAS).2⟩

theorem genuine_stock_log_bound {n : ℕ} (hn : 3 ≤ n) :
    (genuineStock n : ℝ) ≤ (329/800)*(n : ℝ)^2 + n * Real.log (n/2) + 1 := by
  let N := n-1
  let m := N/2
  have hN : (N : ℝ) = n-1 := by dsimp [N]; push_cast [show 1 ≤ n by omega]; rfl
  have hm₁ : 1 ≤ m := by dsimp [m,N]; omega
  have hmR : (m : ℝ) ≤ (n : ℝ)/2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    exact_mod_cast (show m*2 ≤ n by dsimp [m,N]; omega)
  have hlog := Real.log_le_log (show 0 < (m : ℝ) by exact_mod_cast hm₁) hmR
  have hlog0 := Real.log_nonneg (show 1 ≤ (n : ℝ)/2 by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  let T := Icc 1 m
  have hcard : T.card = m := by simp [T,Nat.card_Icc]
  have hterm d (hd : d ∈ T) :
      ((((N/d+2)^2/4-3 : ℕ)) : ℝ) ≤
        (N : ℝ)^2/4 * (1/(d : ℝ)^2) + N*(d : ℝ)⁻¹ - 2 := by
    obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp hd
    have hdiv : 2 ≤ N/d := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by dsimp [m] at hd₂; omega)
    have hq : 3 ≤ (N/d+2)^2/4 := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
      nlinarith
    rw [Nat.cast_sub hq]
    have h₁ : ((((N/d+2)^2/4 : ℕ)) : ℝ) ≤ ((N/d+2 : ℕ) : ℝ)^2/4 := by
      calc
        _ ≤ (((N/d+2)^2 : ℕ) : ℝ)/((4 : ℕ) : ℝ) := Nat.cast_div_le
        _ = _ := by push_cast; rfl
    have h₂ : ((N/d+2 : ℕ) : ℝ) ≤ (N : ℝ)/d+2 := by
      push_cast
      exact add_le_add_right Nat.cast_div_le _
    have h₃ := (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₂ 2)
      (by norm_num : (0 : ℝ) ≤ 4))
    have he : (((N : ℝ)/d+2)^2/4)-3 =
        (N : ℝ)^2/4 * (1/(d : ℝ)^2) + N*(d : ℝ)⁻¹ - 2 := by
      have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      field_simp
      ring
    rw [← he]
    norm_num
    linarith only [h₁,h₃]
  have hsum : (genuineStock n : ℝ) ≤
      (N : ℝ)^2/4 * (∑ d ∈ T, 1/(d : ℝ)^2) +
        N*(∑ d ∈ T, (d : ℝ)⁻¹) - 2*m := by
    rw [genuineStock,Nat.cast_sum]
    refine (sum_le_sum hterm).trans_eq ?_
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul,hcard,mul_comm (m : ℝ) 2]
  have hz := hasSum_zeta_two
  have hzeta : (∑ d ∈ T, 1/(d : ℝ)^2) ≤ Real.pi^2/6 := by
    rw [← hz.tsum_eq]
    exact hz.summable.sum_le_tsum T (fun _ _ => by positivity)
  have hpi : Real.pi^2/6 ≤ (329/200 : ℝ) := by
    have hp := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 2
    linarith only [hp]
  have hh : (∑ d ∈ T, (d : ℝ)⁻¹) ≤ 1+Real.log m := by
    have he : (harmonic m : ℝ) = ∑ d ∈ T, (d : ℝ)⁻¹ := by
      simp only [T,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    rw [← he]
    exact harmonic_le_one_add_log m
  have hq := mul_le_mul_of_nonneg_left (hzeta.trans hpi) (show 0 ≤ (N : ℝ)^2/4 by positivity)
  have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ (N : ℝ) by positivity)
  have hlog' : (N : ℝ) * Real.log m ≤ n*Real.log (n/2) := by
    exact (mul_le_mul_of_nonneg_left hlog (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by rw [hN]; linarith) hlog0)
  have hdiff : (N : ℝ)-2*m ≤ 1 := by
    have h : N ≤ 2*m+1 := by dsimp [m]; omega
    have hr : (N : ℝ) ≤ 2*m+1 := by exact_mod_cast h
    linarith
  have hN2 : (N : ℝ)^2 ≤ (n : ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (by rw [hN]; linarith) 2
  nlinarith only [hsum,hq,hh',hlog',hdiff,hN2]

#print axioms genuine_ap_stock_bound
#print axioms genuine_stock_log_bound

end Erdos272.Nonstarred.Cutoff820
