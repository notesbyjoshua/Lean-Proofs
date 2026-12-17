import Nonstarred.Cutoff820.GenuineStock
import Nonstarred.Cutoff820.ExclusionBudgets

namespace Erdos272.Nonstarred.Cutoff820

open Finset

theorem stock_plus_small_budget {n w : ℕ} (hn : 820 ≤ n)
    (hw : (w : ℝ) ≤ (7/100)*(n : ℝ)^2+3*n) :
    genuineStock n + w ≤ n.choose 2 := by
  have hstock := genuine_stock_log_bound (show 3 ≤ n by omega)
  have hbase : Real.log (410 : ℝ) ≤ 7 := by
    have h : (410 : ℚ) ≤ ∑ i ∈ range 26, (7 : ℚ)^i/i.factorial := by decide +kernel
    have hr := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at hr
    have he := hr.trans (Real.sum_le_exp_of_nonneg (x := 7) (by norm_num) 26)
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 410),Real.exp_le_exp] at he
    exact he
  have hnR : (820 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hlog : Real.log ((n : ℝ)/2) ≤ 6+(n : ℝ)/820 := by
    rw [show (n : ℝ)/2 = 410*((n : ℝ)/820) by ring,
      Real.log_mul (by norm_num) (ne_of_gt (by positivity))]
    linarith only [hbase,Real.log_le_sub_one_of_pos (show 0 < (n : ℝ)/820 by positivity)]
  have hl := mul_le_mul_of_nonneg_left hlog hn0.le
  have hquad := mul_nonneg hn0.le (show 0 ≤ (n : ℝ)-820 by linarith)
  have hs : 2*((genuineStock n : ℝ) + w) ≤ (n : ℝ)*((n : ℝ)-1) := by
    nlinarith only [hstock,hw,hl,hquad,hnR]
  rw [Nat.choose_two_right]
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  have h1 : (1 : ℕ) ≤ n := by omega
  have hsub : (↑(n-1 : ℕ) : ℝ) = (n : ℝ)-1 := by
    simpa only [Nat.cast_one] using (Nat.cast_sub h1 : (↑(n-1 : ℕ) : ℝ) = ↑n - ↑(1 : ℕ))
  rw [← hsub,mul_comm 2] at hs
  exact_mod_cast hs

theorem concentrated_small_avoider_stock_comparisons {n s : ℕ}
    (hn : 820 ≤ n) (hs : 100*s ≤ 7*(n-1)) :
    genuineStock n + 3*(n-2)+4*(n-1) ≤ n.choose 2 ∧
    genuineStock n + (s*(n-2)-s.choose 2+3*(n-1)) ≤ n.choose 2 ∧
    genuineStock n + (n-1)+9*(n-2) ≤ n.choose 2 := by
  have hnR : (820 : ℝ) ≤ n := by exact_mod_cast hn
  have hquad := mul_nonneg (show 0 ≤ (n : ℝ) by positivity)
    (show 0 ≤ (n : ℝ)-820 by linarith)
  have h₁ : (((3*(n-2)+4*(n-1) : ℕ)) : ℝ) ≤ (7/100)*(n : ℝ)^2+3*n := by
    have h : 3*(n-2)+4*(n-1) ≤ 7*n := by omega
    have hR : (((3*(n-2)+4*(n-1) : ℕ)) : ℝ) ≤ 7*n := by exact_mod_cast h
    nlinarith only [hR,hquad,hnR]
  have h₂ : (((s*(n-2)-s.choose 2+3*(n-1) : ℕ)) : ℝ) ≤ (7/100)*(n : ℝ)^2+3*n := by
    have h : s*(n-2)-s.choose 2+3*(n-1) ≤ s*n+3*n := by
      exact Nat.add_le_add ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
        (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have hR : (((s*(n-2)-s.choose 2+3*(n-1) : ℕ)) : ℝ) ≤ s*n+3*n := by exact_mod_cast h
    have hs' : 100*s ≤ 7*n := hs.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have hsR : 100*(s : ℝ) ≤ 7*n := by exact_mod_cast hs'
    have hm := mul_le_mul_of_nonneg_right hsR (show (0 : ℝ) ≤ n by positivity)
    nlinarith only [hR,hm]
  have h₃ : (((n-1+9*(n-2) : ℕ)) : ℝ) ≤ (7/100)*(n : ℝ)^2+3*n := by
    have h : n-1+9*(n-2) ≤ 10*n := by omega
    have hR : (((n-1+9*(n-2) : ℕ)) : ℝ) ≤ 10*n := by exact_mod_cast h
    nlinarith only [hR,hquad,hnR]
  exact ⟨by simpa only [Nat.add_assoc] using stock_plus_small_budget hn h₁,
    stock_plus_small_budget hn h₂,
    by simpa only [Nat.add_assoc] using stock_plus_small_budget hn h₃⟩

private theorem small_rows_have_two_sites {n : ℕ} {F : Finset (Finset ℕ)} {A : Finset ℕ}
    (hF : Admissible n F) (hA : A ∈ F) (hsmall : A.card < 3) : A.card = 2 := by
  have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr (hF.1.2 A hA))
  by_contra hn
  obtain ⟨c,he⟩ := card_eq_one.mp (show A.card = 1 by omega)
  obtain ⟨B,hB,hc⟩ := hF.2 c
  obtain ⟨z,hz⟩ := admissible_pair_meets hF hA hB
  obtain ⟨hzA,hzB⟩ := mem_inter.mp hz
  rw [he,mem_singleton] at hzA
  exact hc (hzA ▸ hzB)

theorem two_point_short_rows_bound {n x y : ℕ} {F S : Finset (Finset ℕ)}
    (hF : Admissible n F) (hSF : S ⊆ F)
    (hcover : ∀ A ∈ S, x ∈ A ∨ y ∈ A) (hsmall : ∀ A ∈ S, A.card < 3) :
    S.card ≤ 2*n := by
  classical
  have hex A : ∃ a b : ℕ, A ∈ S → a ∈ ({x,y} : Finset ℕ) ∧ b ∈ Icc 1 n ∧ A = {a,b} := by
    by_cases hA : A ∈ S
    · obtain ⟨a,b,_,he⟩ := card_eq_two.mp (small_rows_have_two_sites hF (hSF hA) (hsmall A hA))
      have hmeet := hcover A hA
      rw [he] at hmeet
      simp only [mem_insert,mem_singleton] at hmeet
      have ha : a ∈ Icc 1 n := mem_Icc.mpr (hF.1.1.1 A (hSF hA) a (by simp [he]))
      have hb : b ∈ Icc 1 n := mem_Icc.mpr (hF.1.1.1 A (hSF hA) b (by simp [he]))
      rcases hmeet with (h | h) | (h | h)
      · exact ⟨a,b,fun _ => ⟨by simp [← h], hb,he⟩⟩
      · exact ⟨b,a,fun _ => ⟨by simp [← h], ha,he.trans (pair_comm _ _)⟩⟩
      · exact ⟨a,b,fun _ => ⟨by simp [← h], hb,he⟩⟩
      · exact ⟨b,a,fun _ => ⟨by simp [← h], ha,he.trans (pair_comm _ _)⟩⟩
    · exact ⟨0,0,fun h => (hA h).elim⟩
  choose a b hab using hex
  have h : S.card ≤ (({x,y} : Finset ℕ) ×ˢ Icc 1 n).card := by
    apply card_le_card_of_injOn (fun A => (a A,b A))
    · intro A hA
      exact mem_product.mpr ⟨(hab A hA).1,(hab A hA).2.1⟩
    · intro A hA B hB he
      have ha : a A = a B := congrArg Prod.fst he
      have hb : b A = b B := congrArg Prod.snd he
      rw [(hab A hA).2.2,(hab B hB).2.2,ha,hb]
  rw [card_product,Nat.card_Icc,Nat.add_sub_cancel] at h
  exact h.trans (Nat.mul_le_mul_right _ card_le_two)

theorem two_point_small_budget_exclusion {n x y : ℕ}
    {F : Finset (Finset ℕ)} {Bx By : Finset ℕ}
    (hn : 820 ≤ n) (hF : Admissible n F) (hxy : x < y)
    (hxU : x ∈ Icc 1 n) (hyU : y ∈ Icc 1 n)
    (hgeom : (∃ p k, p.Prime ∧ y-x = p^k) ∨
      ∀ A ∈ crookedMembers F, x ∈ A → y ∈ A → A ⊆ Icc x y)
    (hcover : ∀ A ∈ F, x ∈ A ∨ y ∈ A) (hBx : Bx ∈ F) (hx : x ∉ Bx)
    (hBy : By ∈ F) (hy : y ∉ By)
    (hbud : exclusiveContactBudget n x n y (Icc 1 n) Bx +
      exclusiveContactBudget n y n x (Icc 1 n) By ≤ n^2/15) :
    F.card ≤ n.choose 2 := by
  classical
  let C := crookedMembers F
  let A := (F \ C).filter (fun A => 3 ≤ A.card)
  let P := (F \ C).filter (fun A => ¬ 3 ≤ A.card)
  have hC : C ⊆ F := filter_subset _ _
  have hA : A ⊆ F := (filter_subset _ _).trans sdiff_subset
  have hP : P ⊆ F := (filter_subset _ _).trans sdiff_subset
  have hU D (hD : D ∈ C) : D ⊆ Icc 1 n :=
    fun z hz => mem_Icc.mpr (hF.1.1.1 D (hC hD) z hz)
  have ht D (hD : D ∈ C) : D.card ≤ n := by
    simpa [Nat.card_Icc] using card_le_card (hU D hD)
  have hnAP (D : Finset ℕ) (hD : D ∈ C) : ¬ NonemptyAP D := (mem_filter.mp hD).2
  have hc : C.card ≤ (Icc 1 n).card - 2 + exclusiveContactBudget n x n y (Icc 1 n) Bx +
      exclusiveContactBudget n y n x (Icc 1 n) By := by
    rcases hgeom with ⟨p,k,hp,hpow⟩ | hbracket
    · exact two_point_prime_power_crooked_budget hF hC hxy hp hpow hxU hyU hU
        (fun D hD => hcover D (hC hD)) hBx hx hBy hy ht hnAP
    · exact two_point_bracketed_crooked_budget hF hC hxy hxU hyU hU
        (fun D hD => hcover D (hC hD)) hbracket hBx hx hBy hy ht hnAP
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  have ha := genuine_ap_stock_bound hF hA (by
    intro D hD
    obtain ⟨hDC,hsize⟩ := mem_filter.mp hD
    refine ⟨hsize,?_⟩
    by_contra hNA
    exact (mem_sdiff.mp hDC).2 (mem_filter.mpr ⟨hA hD,hNA⟩))
  have hsmall := two_point_short_rows_bound hF hP (fun D hD => hcover D (hP hD))
    (fun D hD => Nat.lt_of_not_ge (mem_filter.mp hD).2)
  have hsplit : A.card + P.card = (F \ C).card := filter_card_add_filter_neg_card_eq_card _
  have hfull := card_sdiff_add_card_eq_card hC
  have hcount : F.card ≤ genuineStock n + (n^2/15+3*n) := by omega
  have hw : ((n^2/15+3*n : ℕ) : ℝ) ≤ (7/100)*(n : ℝ)^2+3*n := by
    have hdiv : (((n^2/15 : ℕ)) : ℝ) ≤ (n : ℝ)^2/15 := by
      calc
        _ ≤ ((n^2 : ℕ) : ℝ)/((15 : ℕ) : ℝ) := Nat.cast_div_le
        _ = _ := by push_cast; rfl
    push_cast
    nlinarith only [hdiv,sq_nonneg (n : ℝ)]
  exact hcount.trans (stock_plus_small_budget hn hw)

#print axioms stock_plus_small_budget
#print axioms concentrated_small_avoider_stock_comparisons
#print axioms two_point_short_rows_bound
#print axioms two_point_small_budget_exclusion

end Erdos272.Nonstarred.Cutoff820
