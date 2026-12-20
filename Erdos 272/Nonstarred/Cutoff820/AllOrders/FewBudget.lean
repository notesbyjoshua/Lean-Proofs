import Nonstarred.Cutoff820.AllOrders.Occupation
import Nonstarred.Cutoff820.AllOrders.FewScalar

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical
variable {n s c : ℕ} {F : Finset (Finset ℕ)} {B : Finset ℕ}

/-- Small lambda. Use the ceiling of T/5 as the integer price for ordinary
rows. The quadratic term of the binomial coefficient absorbs the rounding. -/
theorem ceiling_budget {T I P Y : ℕ} (hn : 820 ≤ n) (ht : T ≤ 5*n)
    (hp : ∀ u : ℕ, 12*I + 12*u*P ≤ 12*n.choose 3 + (u+1)^3 + 12*u*n + 2*n)
    (hy : 4*T*Y ≤ 20*I + T*n) :
    300*T*(P+Y) ≤ 250*n^3 + T^3 + 375*T*n := by
  let u := (T+4)/5
  have hu : T ≤ 5*u := by unfold u; omega
  have hb : 5*u ≤ T+4 := by unfold u; omega
  have h₁ := Nat.pow_le_pow_left (show 5*(u+1) ≤ T+9 by omega) 3
  have h₂ := Nat.pow_le_pow_left ht 2
  have h₃ := Nat.mul_le_mul_right P hu
  have h₄ := Nat.mul_le_mul_right n hb
  nlinarith only [hp u,hy,choose3_eq n,h₁,h₂,h₃,h₄,ht,hn,Nat.mul_le_mul_right n hn]

noncomputable def nonunitRows (F : Finset (Finset ℕ)) :=
  F.filter (fun A => 3 ≤ A.card ∧ NonemptyAP A ∧ A ∉ ordinaryRows F)

theorem nonunit_saving (hn : 820 ≤ n) (hF : Admissible n F) :
    4*((nonunitRows F).card:ℝ)+(n:ℝ)^2 ≤ 4*(genuineStock n:ℝ) := by
  let save := fun d : ℕ => if d=1 then ((n-1)/d+2)^2/4-3 else 0
  have hs : nonunitRows F ⊆ F := filter_subset _ _
  have hh : (nonunitRows F).card + (∑ d ∈ Icc 1 ((n-1)/2), save d) ≤ genuineStock n := by
    apply genuine_ap_stock_bound_with_savings hF hs
    · intro A ha
      obtain ⟨_,hl,hp,_⟩ := mem_filter.mp ha
      exact ⟨hl,hp⟩
    intro d hd U hu h
    unfold save
    split
    · next he =>
      subst d
      have he : U = ∅ := by
        apply eq_empty_iff_forall_not_mem.mpr
        intro A ha
        obtain ⟨_,a,k,hk,he⟩ := h A ha
        obtain ⟨hf,_,_,hi⟩ := mem_filter.mp (hu ha)
        apply hi
        refine mem_filter.mpr ⟨hf,a,a+k-1,?_⟩
        ext x
        rw [he,mem_Icc]
        simp only [mul_one]
        constructor
        · rintro ⟨i,h',rfl⟩
          omega
        · intro h'
          exact ⟨x-a,by omega,by omega⟩
      rw [he,card_empty,zero_add]
    · rw [add_zero]
      exact fixed_step_genuine_stock hF (hu.trans hs) (mem_Icc.mp hd).1 h
  have h₁ : 1 ∈ Icc 1 ((n-1)/2) := mem_Icc.mpr ⟨le_rfl,by omega⟩
  have h₂ := (Nat.add_le_add_left (single_le_sum (f := save) (fun _ _ => Nat.zero_le _) h₁)
    (nonunitRows F).card).trans hh
  have hc : n^2 ≤ 4*save 1 := by
    simp only [save,if_true,Nat.div_one,show n-1+2=n+1 by omega]
    rw [show (n+1)^2=n^2+2*n+1 by ring]
    omega
  have hr : 4*((nonunitRows F).card:ℝ)+(n:ℝ)^2 ≤ 4*(genuineStock n:ℝ) := by
    exact_mod_cast (show 4*(nonunitRows F).card + n^2 ≤ 4*genuineStock n by omega)
  exact hr

theorem nonunit_estimate (hn : 820 ≤ n) (hF : Admissible n F) :
    ((nonunitRows F).card:ℝ) ≤ (129/800+11/1352)*(n:ℝ)^2 := by
  have hr := nonunit_saving hn hF
  have hstock := sharp_stock_bound hn
  have hbase : Real.log (410 : ℝ) ≤ 13/2 := by
    have h : (410 : ℚ) ≤ ∑ i ∈ range 17, (13/2 : ℚ)^i/i.factorial := by decide +kernel
    have hr := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at hr
    have he := hr.trans (Real.sum_le_exp_of_nonneg (x := 13/2) (by norm_num) 17)
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 410),Real.exp_le_exp] at he
    exact he
  have hnR : (820 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hlog : Real.log ((n : ℝ)/2) ≤ 11/2+(n : ℝ)/820 := by
    rw [show (n : ℝ)/2 = 410*((n : ℝ)/820) by ring,
      Real.log_mul (by norm_num) (ne_of_gt (by positivity))]
    linarith only [hbase,Real.log_le_sub_one_of_pos (show 0 < (n : ℝ)/820 by positivity)]
  have hl := mul_le_mul_of_nonneg_left hlog hn0.le
  nlinarith only [hr,hstock,hl,hnR,mul_le_mul_of_nonneg_left hnR hn0.le]

theorem few_count (hn : 820 ≤ n) (hF : Admissible n F)
    (hfew : (shortRows F).card ≤ n-1) (hc : c ∈ Icc 1 n)
    (hb : B ∈ F) (ho : c ∉ B) (hsize : B.card = s) :
    (F.card:ℝ) ≤ ↑((ordinaryRows F).card + (crookedOff F c).card : ℕ) +
      (129/800+11/1352)*(n:ℝ)^2 + (s:ℝ)*n + n := by
  let X := rootedMembers (crookedMembers F) c
  have hsub : F ⊆ (ordinaryRows F ∪ crookedOff F c) ∪ nonunitRows F ∪ X ∪ shortRows F := by
    intro A ha
    by_cases hs : A.card ≤ 3
    · exact mem_union_right _ (mem_filter.mpr ⟨ha,hs⟩)
    by_cases hp : NonemptyAP A
    · by_cases hi : A ∈ ordinaryRows F
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ hi)))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _
          (mem_filter.mpr ⟨ha,by omega,hp,hi⟩)))
    have hk : A ∈ crookedMembers F := mem_filter.mpr ⟨ha,hp⟩
    by_cases hx : c ∈ A
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hk,hx⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_union_right _ (mem_filter.mpr ⟨hk,hx⟩))))
  have hX : X.card ≤ s*n := by
    have h := rooted_contact hF hc hb ho
    rw [hsize] at h
    exact (Nat.le_of_add_right_le h).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hh := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) hX))
    (hfew.trans (Nat.sub_le _ _))))
  have hr := (Nat.cast_le (α := ℝ)).mpr hh
  push_cast at hr ⊢
  linarith only [hr,nonunit_estimate hn hF]

#print axioms ceiling_budget
#print axioms nonunit_estimate
#print axioms few_count
end Erdos272.Nonstarred.Cutoff820.AllOrders
