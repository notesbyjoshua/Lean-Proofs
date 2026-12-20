import Mathlib.Data.Complex.ExponentialBounds
import Nonstarred.Cutoff820.ShortCore820.ScalarCounting
import Nonstarred.Cutoff820.CrossContactGeometry.ResidueStock

namespace Erdos272.Nonstarred.Cutoff820

open Finset

private theorem half_sum {n : ℕ} (hn : 2 ≤ n) :
    (∑ k ∈ Icc 2 n, (k : ℝ)⁻¹) ≤ 1/2 + Real.log ((n : ℝ)/2) := by
  have hi : Icc 2 n = insert 2 (Ico 3 (n+1)) := by
    ext k
    simp only [mem_Icc,mem_insert,mem_Ico]
    omega
  rw [hi,sum_insert (by simp)]
  have hrec : (∑ d ∈ Ico 3 (n+1), (d : ℝ)⁻¹) ≤ Real.log ((n : ℝ)/2) := by
    calc
      (∑ d ∈ Ico 3 (n+1), (d : ℝ)⁻¹) =
          ∑ d ∈ Ico 3 (n+1), (↑(d+1)-1 : ℝ)⁻¹ := by
            simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      _ ≤ ∫ x in (3 : ℝ)..↑(n+1), (x-1)⁻¹ := by
        exact AntitoneOn.sum_le_integral_Ico (by exact_mod_cast (show 3 ≤ n+1 by omega))
          (sub_inv_antitoneOn_Icc_right (by norm_num))
      _ = ∫ x in (2 : ℝ)..n, x⁻¹ := by
        convert intervalIntegral.integral_comp_sub_right (fun x : ℝ => x⁻¹) 1
        · norm_num
        · simp
      _ = Real.log ((n : ℝ)/2) := by
        rw [integral_inv]
        · simp [Set.uIcc_of_le (show (2 : ℝ) ≤ n by exact_mod_cast hn)]
  linarith


private theorem harmonic_cut {m n : ℕ} (hm : 2 ≤ m) (h : 2*m ≤ n) :
    (∑ d ∈ Icc 2 m, (d : ℝ)⁻¹) ≤ Real.log ((n : ℝ)/2)-193/1000 := by
  have hn : 0 < n := by omega
  have hl : (m : ℝ)/2 ≤ ((n : ℝ)/2)/2 := by
    have ht : 2*(m : ℝ) ≤ n := by exact_mod_cast h
    linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hl' := Real.log_le_log (by positivity) hl
  rw [Real.log_div (by positivity : (n : ℝ)/2 ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)] at hl'
  linarith only [hl',half_sum hm,Real.log_two_gt_d9]

theorem half_exception_bound {n : ℕ} (hn : 820 ≤ n) :
    (reducedExceptionBound n : ℝ) ≤ (232/100+2*Real.log ((n : ℝ)/2))*n := by
  let m := n/2
  have hm : 2 ≤ m := by unfold m; omega
  have hsplit : Icc 2 n = Icc 2 m ∪ Ioc m n := by
    ext k
    simp only [mem_union,mem_Icc,mem_Ioc]
    unfold m at *
    omega
  have hd : Disjoint (Icc 2 m) (Ioc m n) :=
    disjoint_left.mpr (fun _ hx hy => not_lt_of_ge (mem_Icc.mp hx).2 (mem_Ioc.mp hy).1)
  have htail : 2*(∑ k ∈ Ioc m n, (n-1)/k) ≤ n := by
    have hb : (∑ k ∈ Ioc m n, (n-1)/k) ≤ ∑ _ ∈ Ioc m (n-1), 1 := by
      rw [show Ioc m n = insert n (Ioc m (n-1)) by
        ext k
        simp only [mem_insert,mem_Ioc]
        unfold m at *
        omega, sum_insert (by simp; omega), Nat.div_eq_of_lt (show n-1 < n by omega),zero_add]
      apply sum_le_sum
      intro k hk
      have hk' := (mem_Ioc.mp hk).1
      have ht : (n-1)/k < 2 :=
        (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr (by unfold m at *; omega)
      omega
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,Nat.card_Ioc] at hb
    unfold m at *
    omega
  have ht : 2*((∑ k ∈ Ioc m n, (n-1)/k : ℕ) : ℝ) ≤ n := by exact_mod_cast htail
  have hterm k (hk : k ∈ Icc 2 m) :
      (((n-1)/k : ℕ) : ℝ) ≤ n*((k : ℝ)⁻¹) := by
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k from lt_of_lt_of_le (by decide : 0 < 2) (mem_Icc.mp hk).1)
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ hkpos).mpr
    exact_mod_cast (Nat.div_mul_le_self (n-1) k).trans (Nat.sub_le _ _)
  have hsum := sum_le_sum (s := Icc 2 m) hterm
  rw [← mul_sum] at hsum
  have hsum' := hsum.trans (mul_le_mul_of_nonneg_left (harmonic_cut (n := n) hm (by unfold m; omega))
    (show (0 : ℝ) ≤ n by positivity))
  have hp : (((17*(n-1)/10 : ℕ)) : ℝ) ≤ 17*(n : ℝ)/10 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 10)).mpr
    exact_mod_cast (Nat.div_mul_le_self (17*(n-1)) 10).trans
      (Nat.mul_le_mul_left 17 (Nat.sub_le _ _))
  unfold reducedExceptionBound
  rw [hsplit,sum_union hd,Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  rw [Nat.cast_sum] at ht
  rw [Nat.cast_sum,Nat.cast_sum]
  linarith only [hsum',hp,ht,show (0 : ℝ) ≤ n by positivity]

theorem sharp_stock_bound {n : ℕ} (hn : 820 ≤ n) :
    (genuineStock n : ℝ) ≤ (329/800)*(n : ℝ)^2 + n * Real.log (n/2) + 1 - n := by
  let N := n-1
  let m := N/2
  have hN : (N : ℝ) = n-1 := by dsimp [N]; push_cast [show 1 ≤ n by omega]; rfl
  have hm₁ : 1 ≤ m := by dsimp [m,N]; omega
  have hmR : (m : ℝ) ≤ (n : ℝ)/2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    exact_mod_cast (show m*2 ≤ n by dsimp [m,N]; omega)
  have hlog := Real.log_le_log (show 0 < (m : ℝ) by exact_mod_cast hm₁) hmR
  have hlog0 := Real.log_nonneg (show 1 ≤ (n : ℝ)/2 by
    have : (820 : ℝ) ≤ n := by exact_mod_cast hn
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

  have hm : 2 ≤ m := by unfold m N; omega
  have hh : (∑ d ∈ T, (d : ℝ)⁻¹) ≤ 807/1000+Real.log (n/2) := by
    rw [show T = insert 1 (Icc 2 m) by
      ext k
      simp only [T,mem_insert,mem_Icc]
      omega, sum_insert (by simp)]
    norm_num
    linarith only [harmonic_cut (n := n) hm (by unfold m N; omega)]
  have hq := mul_le_mul_of_nonneg_left (hzeta.trans hpi) (show 0 ≤ (N : ℝ)^2/4 by positivity)
  have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ (N : ℝ) by positivity)
  have hdiff : (N : ℝ)-2*m ≤ 1 := by
    have h : N ≤ 2*m+1 := by dsimp [m]; omega
    have hr : (N : ℝ) ≤ 2*m+1 := by exact_mod_cast h
    linarith
  have hnR : (820 : ℝ) ≤ n := by exact_mod_cast hn
  rw [hN] at hq hh' hdiff
  rw [hN] at hsum
  linarith only [hsum,hq,hh',hlog0,hdiff,hnR]

theorem rooted_exact_slots {n c : ℕ} {F S : Finset (Finset ℕ)}
    {B : Finset ℕ} (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hS : S ⊆ rootedMembers (crookedMembers F) c) (hBF : B ∈ F) (hBc : c ∉ B)
    (hB : ∀ A ∈ S, (A ∩ B).Nonempty) :
    S.card + (n-1-B.card).choose 2 ≤ (n-1).choose 2 +(exceptionSlots n c n).card := by
  classical
  let G := S.filter (fun A => hittingDefect A B c)
  let E := S \ G
  have hGS : G ⊆ S := filter_subset _ _
  have hES : E ⊆ S := sdiff_subset
  have hground A (hA : A ∈ S) : A ⊆ Icc 1 n :=
    fun x hx => mem_Icc.mpr (hF.1.1.1 A (mem_filter.mp (mem_filter.mp (hS hA)).1).1 x hx)
  have hE : E.card ≤ (exceptionSlots n c n).card := by
    have hex A : ∃ x y, A ∈ E →
        RootPairDefect A c x y ∧ ExceptionalPairShape n c n {x,y} := by
      by_cases hA : A ∈ E
      · obtain ⟨b,hb⟩ := hB A (hES hA)
        obtain ⟨hbA,hbB⟩ := mem_inter.mp hb
        obtain ⟨hcrook,hcA⟩ := mem_filter.mp (hS (hES hA))
        have hno : ¬ hittingDefect A {b} c := by
          rintro ⟨x,y,z,hdef,hcT,w,hw⟩
          obtain ⟨hwT,hwB⟩ := mem_inter.mp hw
          have hbad : hittingDefect A B c :=
            ⟨x,y,z,hdef,hcT,w,mem_inter.mpr ⟨hwT,(mem_singleton.mp hwB).symm ▸ hbB⟩⟩
          exact (mem_sdiff.mp hA).2 (mem_filter.mpr ⟨hES hA,hbad⟩)
        have hbrd := hground A (hES hA)
        have hsize : A.card ≤ n := by
          simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card hbrd
        obtain ⟨x,y,hdef,hshape⟩ := exception_owner_has_shape hbrd (mem_filter.mp hcrook).2
          hcA hbA (fun he => hBc (he ▸ hbB)) hsize hno
        exact ⟨x,y,fun _ => ⟨hdef,hshape⟩⟩
      · exact ⟨0,0,fun h => (hA h).elim⟩
    choose x y hxy using hex
    apply card_le_card_of_injOn (fun A => ({x A,y A} : Finset ℕ))
    · intro A hA
      exact exceptional_shape_mem_slots hc (hxy A hA).2
    · intro A hA D hD he
      apply root_pair_defect_private hF.1.1
        (mem_filter.mp (mem_filter.mp (hS (hES hA))).1).1
        (mem_filter.mp (mem_filter.mp (hS (hES hD))).1).1 (hxy A hA).1
      change ({x A,y A} : Finset ℕ) = {x D,y D} at he
      rw [he]
      exact root_pair_defect_subset (hxy D hD).1

  have hsub : B ⊆ noncentralGround n c := by
    intro x hx
    exact mem_erase.mpr ⟨fun he => hBc (he ▸ hx),mem_Icc.mpr (hF.1.1.1 B hBF x hx)⟩
  obtain ⟨Z,hZ,he,pair,hp,hi⟩ := subfamily_rooted_hitting_catalogue hF hBc hS
    ⟨E,hE,fun A hA hn => by
      by_contra h
      exact hn (mem_sdiff.mpr ⟨hA,fun ha => h (mem_filter.mp ha).2⟩)⟩
  exact rooted_hit_slot_count hc hsub hZ he pair (fun A ha => ⟨(hp A ha).1,(hp A ha).2.1⟩) hi

#print axioms half_exception_bound
#print axioms sharp_stock_bound
#print axioms rooted_exact_slots
end Erdos272.Nonstarred.Cutoff820
