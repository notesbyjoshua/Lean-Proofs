import Nonstarred.OneSidedAssemblyLean.CenterLarge
import Nonstarred.OneSidedAssemblyLean.CenterDensity
import Nonstarred.OneSidedAssemblyLean.CenterHitting
import Nonstarred.OneSidedAssemblyLean.TailFromCenter
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Erdos272.Nonstarred

open Finset

noncomputable def centerScale (n : ℕ) : ℝ := ((n : ℝ)/1220000)^(1/21 : ℝ)

noncomputable def centerShortAvoider (n : ℕ) : ℕ := ⌈609*centerScale n^7⌉₊

noncomputable def centerShortFamily (n : ℕ) : ℕ := ⌈1948*centerScale n^9⌉₊

noncomputable def centerMinimumSize (n : ℕ) : ℝ := (331/2)*centerScale n^14

private theorem center_scale_spec {n : ℕ} (hn : 1220000 ≤ n) :
    1 ≤ centerScale n ∧ (n : ℝ) = 1220000*centerScale n^21 := by
  have h : 1 ≤ (n : ℝ)/1220000 := by
    have h' : (1220000 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  unfold centerScale
  refine ⟨Real.one_le_rpow h (by norm_num),?_⟩
  rw [← Real.rpow_natCast _ 21, ← Real.rpow_mul (by positivity)]
  norm_num
  ring

private theorem scale_pow_mono {x : ℝ} (hx : 1 ≤ x) {i j : ℕ} (hij : i ≤ j) :
    x^i ≤ x^j := pow_le_pow_right₀ hx hij

private theorem ceil_scaled {x a : ℝ} {k : ℕ} (hx : 1 ≤ x) (ha : 0 ≤ a) :
    a*x^k ≤ (⌈a*x^k⌉₊ : ℝ) ∧ (⌈a*x^k⌉₊ : ℝ) ≤ (a+1)*x^k := by
  refine ⟨Nat.le_ceil _,?_⟩
  have hp : 1 ≤ x^k := one_le_pow₀ hx
  have hh := Nat.ceil_lt_add_one (show 0 ≤ a*x^k by positivity)
  linarith only [hh,hp]

private theorem scaled_ratio {x a b : ℝ} (hx : 1 ≤ x) (ha : 0 ≤ a)
    (hb : 0 < b) {i j : ℕ} (hij : i ≤ j) :
    (a*x^i)/(b*x^j) ≤ a/b := by
  apply (div_le_iff₀ (by positivity : 0 < b*x^j)).mpr
  have h := mul_le_mul_of_nonneg_left (scale_pow_mono hx hij) ha
  have he : (a/b)*(b*x^j) = a*x^j := by field_simp <;> ring
  rwa [he]

private theorem scaled_log {x : ℝ} (hx : 1 ≤ x) :
    Real.log (1220000*x^21) ≤ (14015/1000)*x^2 := by
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have h := Real.log_le_sub_one_of_pos (show 0 < x by linarith)
  nlinarith only [refined_log_at_base,h,hx,sq_nonneg (x-1)]

private theorem scaled_exceptions {x : ℝ} (hx : 1 ≤ x) :
    tailExceptions (Real.log (1220000*x^21)) ≤ 39*x^4 := by
  have hl := scaled_log hx
  have hz := Real.log_nonneg (show 1 ≤ 1220000*x^21 by
    have hp : 1 ≤ x^21 := one_le_pow₀ hx
    linarith)
  have hp : 1 ≤ x^2 := one_le_pow₀ hx
  have hterm : 82/100+(4/15)*Real.log (1220000*x^21) ≤
      (82/100+(4/15)*(14015/1000))*x^2 := by linarith
  have hs := pow_le_pow_left₀ (show 0 ≤ 82/100+(4/15)*Real.log (1220000*x^21)
    by linarith) hterm 2
  have hpow := scale_pow_mono hx (show 2 ≤ 4 by decide)
  have hl' : Real.log (1220000*x^21) ≤ (14015/1000)*x^4 :=
    hl.trans (mul_le_mul_of_nonneg_left hpow (by norm_num))
  unfold tailExceptions
  nlinarith only [hs,hl',show 0 ≤ x^4 by positivity]

private theorem scaled_large_loss {x a : ℝ} {k : ℕ} (hx : 1 ≤ x)
    (ha : 0 < a) (hk : 21 ≤ 3*k) {w : ℝ} (hw : a*x^k ≤ w) :
    10*(1220000*x^21)/w^3+(86/5)/w ≤ 12200000/a^3+(86/5)/a := by
  have hax : 0 < a*x^k := by positivity
  have h₁ := div_le_div_of_nonneg_left (show 0 ≤ 10*(1220000*x^21) by positivity)
    (pow_pos hax 3) (pow_le_pow_left₀ hax.le hw 3)
  have h₂ := div_le_div_of_nonneg_left (show 0 ≤ (86/5 : ℝ) by norm_num) hax hw
  have h₃ := scaled_ratio hx (show 0 ≤ (12200000 : ℝ) by norm_num) (pow_pos ha 3) hk
  rw [mul_pow,← pow_mul, Nat.mul_comm k 3] at h₁
  have h₁' : 10*(1220000*x^21)/w^3 ≤ 12200000/a^3 := by
    rw [show 10*(1220000*x^21) = 12200000*x^21 by ring] at h₁ ⊢
    exact h₁.trans h₃
  have h₄ := scaled_ratio hx (show 0 ≤ (86/5 : ℝ) by norm_num) ha (Nat.zero_le k)
  rw [pow_zero,mul_one] at h₄
  exact add_le_add h₁' (h₂.trans h₄)

noncomputable def centerLargeLoss (n w : ℕ) : ℝ :=
  10*(n : ℝ)/(w : ℝ)^3+(86/5)/(w : ℝ)

theorem center_uniform_bootstrap_margins {n : ℕ} (hn : 1220000 ≤ n) :
    let v := centerShortAvoider n
    let t := centerShortFamily n
    let u := n/200
    let e := tailExceptions (Real.log n)
    let m₀ := centerMinimumSize n
    50 ≤ v ∧ 50 ≤ u ∧ 120 ≤ t ∧ v ≤ t ∧
      m₀*(v+e)/(n : ℝ) < 8873/100000 ∧
      (u+e)/(n : ℝ)+centerLargeLoss n v < 8873/100000 ∧
      (1/12 : ℝ)+e/(n : ℝ)+centerLargeLoss n u < 8873/100000 ∧
      (782/10000 : ℝ)+centerLargeLoss n t < 8873/100000 := by
  dsimp only
  obtain ⟨hx,hnx⟩ := center_scale_spec hn
  let x := centerScale n
  change 1 ≤ x at hx
  change (n : ℝ) = 1220000*x^21 at hnx
  have hx0 : 0 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  obtain ⟨hv₀,hv₁⟩ := ceil_scaled (k := 7) hx (show 0 ≤ (609 : ℝ) by norm_num)
  obtain ⟨ht₀,_⟩ := ceil_scaled (k := 9) hx (show 0 ≤ (1948 : ℝ) by norm_num)
  change 609*x^7 ≤ (centerShortAvoider n : ℝ) at hv₀
  norm_num at hv₁
  change (centerShortAvoider n : ℝ) ≤ 610*x^7 at hv₁
  change 1948*x^9 ≤ (centerShortFamily n : ℝ) at ht₀
  have hp₇ : 1 ≤ x^7 := one_le_pow₀ hx
  have hp₉ : 1 ≤ x^9 := one_le_pow₀ hx
  have hp₂₁ : 1 ≤ x^21 := one_le_pow₀ hx
  have hfloor : (n : ℝ)/200-1 ≤ ((n/200 : ℕ) : ℝ) := by
    have hh : (n : ℝ) ≤ 200*(((n/200 : ℕ) : ℝ)+1) := by
      exact_mod_cast (show n ≤ 200*(n/200+1) by omega)
    linarith
  have hu : 6099*x^21 ≤ ((n/200 : ℕ) : ℝ) := by rw [hnx] at hfloor; linarith
  have hU : ((n/200 : ℕ) : ℝ)/(n : ℝ) ≤ 1/200 := by
    apply (div_le_iff₀ (show 0 < (n : ℝ) by exact_mod_cast (show 0 < n by omega))).2
    have hh : 200*((n/200 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show 200*(n/200) ≤ n by omega)
    linarith
  have hV := scaled_large_loss hx (show 0 < (609 : ℝ) by norm_num) (show 21 ≤ 3*7 by decide) hv₀
  have hW := scaled_large_loss hx (show 0 < (6099 : ℝ) by norm_num) (show 21 ≤ 3*21 by decide) hu
  have hT := scaled_large_loss hx (show 0 < (1948 : ℝ) by norm_num) (show 21 ≤ 3*9 by decide) ht₀
  have hE : tailExceptions (Real.log n) ≤ 39*x^4 := by rw [hnx]; exact scaled_exceptions hx
  have hEn : tailExceptions (Real.log n)/(n : ℝ) ≤ 39/1220000 := by
    rw [hnx]
    exact (div_le_div_of_nonneg_right (scaled_exceptions hx) (by positivity)).trans
      (scaled_ratio hx (by norm_num) (by norm_num) (show 4 ≤ 21 by decide))
  have hM : centerMinimumSize n*((centerShortAvoider n : ℝ)+tailExceptions (Real.log n))/(n : ℝ)
      ≤ (331/2)*649/1220000 := by
    have hp := scale_pow_mono hx (show 4 ≤ 7 by decide)
    have hb : (centerShortAvoider n : ℝ)+tailExceptions (Real.log n) ≤ 649*x^7 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hb
      (show 0 ≤ centerMinimumSize n by unfold centerMinimumSize; positivity)
    change (331/2)*x^14*((centerShortAvoider n : ℝ)+tailExceptions (Real.log n)) ≤
      (331/2)*x^14*(649*x^7) at hmul
    have he : (331/2 : ℝ)*x^14*(649*x^7) = ((331/2)*649)*x^21 := by ring
    rw [he,hnx] at hmul
    rw [hnx]
    exact (div_le_div_of_nonneg_right hmul (show 0 ≤ (1220000 : ℝ)*x^21 from
      mul_nonneg (by norm_num) (pow_nonneg hx0 _))).trans
      (scaled_ratio (a := (331/2)*649) (b := 1220000) hx (by norm_num) (by norm_num)
        (show 21 ≤ 21 by decide))
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact_mod_cast (show (50 : ℝ) ≤ centerShortAvoider n by linarith)
  · omega
  · exact_mod_cast (show (120 : ℝ) ≤ centerShortFamily n by linarith)
  · have h := scale_pow_mono hx (show 7 ≤ 9 by decide)
    exact_mod_cast (show (centerShortAvoider n : ℝ) ≤ centerShortFamily n by linarith)
  · linarith only [hM]
  · unfold centerLargeLoss
    rw [add_div,hnx]
    rw [hnx] at hU hEn
    linarith only [hU,hEn,hV]
  · unfold centerLargeLoss
    rw [hnx]
    rw [hnx] at hEn
    linarith only [hEn,hW]
  · unfold centerLargeLoss
    rw [hnx]
    linarith only [hT]

#print axioms center_uniform_bootstrap_margins


theorem center_density_uniform {n : ℕ} {F : Finset (Finset ℕ)}
    (hn : 1220000 ≤ n) (hF : Admissible n F) (hsize : n.choose 2+2 ≤ F.card) :
    (8873/100000 : ℝ)*(n : ℝ)^2 ≤ (crookedMembers F).card := by
  obtain ⟨hx,hnx⟩ := center_scale_spec hn
  let x := centerScale n
  change 1 ≤ x at hx
  change (n : ℝ) = 1220000*x^21 at hnx
  have hx0 : 0 ≤ x := by linarith
  have hlog := scaled_log hx
  have hpow := scale_pow_mono hx (show 2 ≤ 21 by decide)
  have h₁ : (1 : ℝ) ≤ x^21 := one_le_pow₀ hx
  have hm : 1+Real.log n+3/2 ≤ (2/100000 : ℝ)*n := by
    rw [hnx]
    linarith only [hlog,hpow,h₁]
  have h := mul_le_mul_of_nonneg_right hm (show 0 ≤ (n : ℝ) by positivity)
  linarith only [non_ap_density_26 hF hsize,h,show (n : ℝ)^2 = n*n by ring]

theorem center_selection_from_short_count {n : ℕ} {F : Finset (Finset ℕ)}
    (hn : 1220000 ≤ n) (hF : Admissible n F) (hsize : n.choose 2+2 ≤ F.card)
    (hshort : (∀ c ∈ Icc 1 n, ∃ B ∈ F, c ∉ B ∧ B.card ≤ centerShortAvoider n) →
      (∀ A ∈ crookedMembers F, centerMinimumSize n < (A.card : ℝ)) →
      (((crookedMembers F).filter fun A => A.card ≤ centerShortFamily n).card : ℝ)
        ≤ (3/40)*(n : ℝ)^2) :
    ∃ c ∈ Icc 1 n, ∀ B ∈ F, c ∉ B → (n : ℝ)/12 < (B.card : ℝ) := by
  classical
  let v := centerShortAvoider n
  let t := centerShortFamily n
  let u := n/200
  let e := tailExceptions (Real.log n)
  let m₀ := centerMinimumSize n
  let N : ℝ := n
  let S := crookedMembers F
  obtain ⟨hv,hu,ht,_,hm,hfirst,hsecond,hlower⟩ := center_uniform_bootstrap_margins hn
  have hN : 0 < N := by dsimp [N]; exact_mod_cast (show 0 < n by omega)
  have hd := center_density_uniform hn hF hsize
  have hcount (w : ℕ) (hw : 50 ≤ w) :
      ((largeMembers S w).card : ℝ) ≤ centerLargeLoss n w*N^2 := by
    have hh := center_large_member_bound (by omega : 1 < n) hw hF
    convert hh using 1
    unfold centerLargeLoss
    dsimp [N]
    ring
  have hm' : m₀*N*(v+e) < S.card := by
    have h := (div_lt_iff₀ hN).mp hm
    have hh := mul_lt_mul_of_pos_right h hN
    linarith only [hd,hh,show m₀*N*(v+e) = m₀*((v : ℝ)+e)*N by ring]
  have hfirst' : N*(u+e)+centerLargeLoss n v*N^2 < S.card := by
    have h := mul_lt_mul_of_pos_right hfirst (sq_pos_of_pos hN)
    have he : (((u : ℝ)+e)/N+centerLargeLoss n v)*N^2 =
        N*(u+e)+centerLargeLoss n v*N^2 := by field_simp <;> ring
    change (((u : ℝ)+e)/N+centerLargeLoss n v)*N^2 < _ at h
    rw [he] at h
    exact h.trans_le hd
  have hsecond' : N*(N/12+e)+centerLargeLoss n u*N^2 < S.card := by
    have h := mul_lt_mul_of_pos_right hsecond (sq_pos_of_pos hN)
    have he : (1/12+e/N+centerLargeLoss n u)*N^2 =
        N*(N/12+e)+centerLargeLoss n u*N^2 := by field_simp <;> ring
    change (1/12+e/N+centerLargeLoss n u)*N^2 < _ at h
    rw [he] at h
    exact h.trans_le hd
  have hsmallfamily : (782/10000 : ℝ)*N^2 ≤ ((S.filter fun A => A.card ≤ t).card : ℝ) := by
    have hp : ((S.filter fun A => A.card ≤ t).card : ℝ) + (largeMembers S t).card = S.card := by
      exact_mod_cast (show (S.filter fun A => A.card ≤ t).card+(largeMembers S t).card = S.card by
        simpa only [not_le,largeMembers] using
          (filter_card_add_filter_neg_card_eq_card (s := S) (fun A => A.card ≤ t)))
    have h := mul_lt_mul_of_pos_right hlower (sq_pos_of_pos hN)
    rw [add_mul] at h
    linarith only [hp,h,hcount t (by omega),hd]
  exact center_selection_from_count_estimates hF
    (show 0 ≤ m₀ by dsimp [m₀,centerMinimumSize]; positivity)
    hm' hfirst' hsecond' (hcount v hv) (hcount u hu) hsmallfamily
    (by nlinarith only [sq_pos_of_pos hN]) hshort
    (fun _ hc _ hB hBc => actual_center_hitting_bound (by omega) hF hc hB hBc)

theorem exact_tail_from_short_count (n : ℕ) (hn : 1220000 ≤ n)
    (hshort : ∀ F : Finset (Finset ℕ), Admissible n F → n.choose 2+2 ≤ F.card →
      (∀ c ∈ Icc 1 n, ∃ B ∈ F, c ∉ B ∧ B.card ≤ centerShortAvoider n) →
      (∀ A ∈ crookedMembers F, centerMinimumSize n < (A.card : ℝ)) →
      (((crookedMembers F).filter fun A => A.card ≤ centerShortFamily n).card : ℝ)
        ≤ (3/40)*(n : ℝ)^2) :
    ExactValue n (n.choose 2+1) := by
  apply refined_tail_from_selected_center n hn
  intro F hF hsize
  exact center_selection_from_short_count hn hF hsize (hshort F hF hsize)

#print axioms center_selection_from_short_count
#print axioms exact_tail_from_short_count

private theorem log_bound_by_finite_exp {a b : ℚ} (ha : 0 < a) (hb : 0 ≤ b)
    (h : a ≤ ∑ i ∈ range 36, b^i/i.factorial) : Real.log (a : ℝ) ≤ b := by
  have hr := (Rat.cast_le (K := ℝ)).2 h
  push_cast at hr
  have hs := hr.trans (Real.sum_le_exp_of_nonneg (x := (b : ℝ)) (by exact_mod_cast hb) 36)
  rwa [← Real.exp_log (by exact_mod_cast ha : (0 : ℝ) < a),Real.exp_le_exp] at hs

private theorem center_t_log : Real.log 1949 ≤ (758/100 : ℝ) := by
  have h := log_bound_by_finite_exp (a := 1949) (b := 758/100) (by norm_num) (by norm_num)
    (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem linear_inv_endpoint_bound {a b m e C : ℝ}
    (ha : 0 < a) (ham : a ≤ m) (hmb : m ≤ b) (hC : 0 ≤ C) :
    e*m+C/m ≤ max (e*a+C/a) (e*b+C/b) := by
  have hm := ha.trans_le ham
  have hb := hm.trans_le hmb
  have hinv : 1/m ≤ (a+b-m)/(a*b) := by
    apply (div_le_div_iff₀ hm (mul_pos ha hb)).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr ham) (sub_nonneg.mpr hmb)]
  have hh := add_le_add_left (mul_le_mul_of_nonneg_left hinv hC) (e*m)
  rw [mul_one_div] at hh
  have heq (x y : ℝ) :
      (e*x+C*((a+b-x)/(a*b)))-(e*y+C*((a+b-y)/(a*b))) =
        (e-C/(a*b))*(x-y) := by ring
  by_cases hp : 0 ≤ e-C/(a*b)
  · have he : e*b+C*((a+b-b)/(a*b)) = e*b+C/b := by field_simp <;> ring
    have hf := heq b m
    rw [he] at hf
    have hM := mul_nonneg hp (sub_nonneg.mpr hmb)
    exact hh.trans ((show e*m+C*((a+b-m)/(a*b)) ≤ e*b+C/b by linarith only [hf,hM]).trans
      (le_max_right _ _))
  · have he : e*a+C*((a+b-a)/(a*b)) = e*a+C/a := by field_simp <;> ring
    have hf := heq m a
    rw [he] at hf
    have hM := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hp) (sub_nonneg.mpr ham)
    exact hh.trans ((show e*m+C*((a+b-m)/(a*b)) ≤ e*a+C/a by linarith only [hf,hM]).trans
      (le_max_left _ _))

noncomputable def centerShortExceptions (n : ℕ) : ℝ :=
  (82/100+(4/15)*Real.log (centerShortFamily n))^2/2+2*Real.log n

theorem center_short_normalized_margin {n m : ℕ} (hn : 1220000 ≤ n)
    (hm₀ : centerMinimumSize n ≤ (m : ℝ)) (hmv : m ≤ centerShortAvoider n) :
    (m : ℝ)*centerShortExceptions n/n+(203/20)/(m : ℝ)+
      (centerShortAvoider n : ℝ)/((11/200)*(n : ℝ))+
      (11/200)*(1+Real.log n)/((883/1000)*(n : ℝ)) ≤ 3/40 := by
  obtain ⟨hx,hnx⟩ := center_scale_spec hn
  let x := centerScale n
  change 1 ≤ x at hx
  change (n : ℝ) = 1220000*x^21 at hnx
  have hxpos : 0 < x := by linarith
  let a : ℝ := (331/2)*x^14
  let b : ℝ := 610*x^7
  let e : ℝ := centerShortExceptions n
  change a ≤ (m : ℝ) at hm₀
  have ha : 0 < a := by dsimp [a]; positivity
  have hV := (ceil_scaled (k := 7) hx (show 0 ≤ (609 : ℝ) by norm_num)).2
  norm_num at hV
  change (centerShortAvoider n : ℝ) ≤ b at hV
  have hb : (m : ℝ) ≤ b := (by exact_mod_cast hmv : (m : ℝ) ≤ centerShortAvoider n).trans hV
  have ht := ceil_scaled (k := 9) hx (show 0 ≤ (1948 : ℝ) by norm_num)
  have hT : (centerShortFamily n : ℝ) ≤ 1949*x^9 := by
    norm_num at ht
    exact ht.2
  have hT₀ : 1 ≤ (centerShortFamily n : ℝ) := by
    have hp : 1 ≤ x^9 := one_le_pow₀ hx
    have htLower : 1948*x^9 ≤ (centerShortFamily n : ℝ) := ht.1
    linarith only [htLower,hp]
  have hlogT : Real.log (centerShortFamily n) ≤ (758/100)*x^2 := by
    have hl := Real.log_le_log (show 0 < (centerShortFamily n : ℝ) by linarith) hT
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hl
    norm_num at hl
    have hl' := Real.log_le_sub_one_of_pos hxpos
    nlinarith only [hl,hl',center_t_log,hx,sq_nonneg (x-1)]
  have hlogN : Real.log n ≤ (14015/1000)*x^2 := by rw [hnx]; exact scaled_log hx
  have hx₂ : 1 ≤ x^2 := one_le_pow₀ hx
  have hp := scale_pow_mono hx (show 2 ≤ 4 by decide)
  have he : e ≤ 33*x^4 := by
    have hs : 82/100+(4/15)*Real.log (centerShortFamily n) ≤
        (82/100+(4/15)*(758/100))*x^2 := by linarith only [hlogT,hx₂]
    have hsq := pow_le_pow_left₀ (show 0 ≤ 82/100+(4/15)*Real.log (centerShortFamily n) by
      linarith only [Real.log_nonneg hT₀]) hs 2
    dsimp [e,centerShortExceptions]
    nlinarith only [hsq,hlogN,hp,show 0 ≤ x^4 by positivity]
  have hEn : e/(n : ℝ) ≤ (33*x^4)/(1220000*x^21) := by
    change e/(n : ℝ) ≤ _
    rw [hnx]
    exact div_le_div_of_nonneg_right he (by positivity)
  have hh (A : ℝ) (i : ℕ) (hA : 0 < A) (hi : i+4 ≤ 21) :
      (e/(n : ℝ))*(A*x^i)+(203/20)/(A*x^i) ≤ (33*A)/1220000+(203/20)/A := by
    have hfirst := mul_le_mul_of_nonneg_right hEn (show 0 ≤ A*x^i by positivity)
    have hf : 33*x^4/(1220000*x^21)*(A*x^i) = (33*A)*x^(i+4)/(1220000*x^21) := by
      rw [pow_add]; ring
    rw [hf] at hfirst
    have hfirst' := hfirst.trans (scaled_ratio hx (by positivity) (by norm_num) hi)
    have hs := scaled_ratio hx (show 0 ≤ (203/20 : ℝ) by norm_num) hA (Nat.zero_le i)
    rw [pow_zero,mul_one] at hs
    exact add_le_add hfirst' hs
  have ha' := hh (331/2) 14 (by norm_num) (by decide)
  have hb' := hh 610 7 (by norm_num) (by decide)
  change e/(n : ℝ)*a+(203/20)/a ≤ _ at ha'
  change e/(n : ℝ)*b+(203/20)/b ≤ _ at hb'
  have hmid := linear_inv_endpoint_bound (e := e/(n : ℝ)) ha hm₀ hb
    (show 0 ≤ (203/20 : ℝ) by norm_num)
  have hM : e/(n : ℝ)*(m : ℝ)+(203/20)/(m : ℝ) ≤ 6582/100000 := by
    refine hmid.trans (max_le ?_ ?_)
    · exact ha'.trans (by norm_num)
    · exact hb'.trans (by norm_num)
  have hVn : (centerShortAvoider n : ℝ)/((11/200)*(n : ℝ)) ≤ 610/((11/200)*1220000) := by
    rw [hnx,← mul_assoc]
    exact (div_le_div_of_nonneg_right hV (by positivity)).trans
      (scaled_ratio hx (by norm_num) (by norm_num) (show 7 ≤ 21 by decide))
  have hH : (11/200 : ℝ)*(1+Real.log n)/((883/1000)*(n : ℝ)) ≤
      (11/200)*(15015/1000)/((883/1000)*1220000) := by
    rw [hnx,← mul_assoc]
    rw [hnx] at hlogN
    have hs : (11/200 : ℝ)*(1+Real.log (1220000*x^21)) ≤ ((11/200)*(15015/1000))*x^2 := by
      linarith only [hlogN,hx₂]
    exact (div_le_div_of_nonneg_right hs (by positivity)).trans
      (scaled_ratio hx (by norm_num) (by norm_num) (show 2 ≤ 21 by decide))
  dsimp only [e] at hM
  rw [show (m : ℝ)*centerShortExceptions n/n = centerShortExceptions n/n*(m : ℝ) by ring]
  linarith only [hM,hVn,hH]

#print axioms center_short_normalized_margin


theorem center_short_floor_bounds {n m : ℕ} (hn : 1220000 ≤ n)
    (hm : centerMinimumSize n ≤ (m : ℝ)) :
    let h := 11*m/200
    let L := m-1-2*h
    3*h+3 ≤ m ∧ 0 < L ∧
      (883/1000 : ℝ)*m ≤ (L : ℝ) ∧
      (h : ℝ) ≤ (11/200)*m ∧
      (11/200 : ℝ)*m ≤ (h : ℝ)+1 := by
  dsimp only
  let h := 11*m/200
  let L := m-1-2*h
  obtain ⟨hx,_⟩ := center_scale_spec hn
  have hp : 1 ≤ centerScale n^14 := one_le_pow₀ hx
  have hmR : (331/2 : ℝ) ≤ m := by unfold centerMinimumSize at hm; linarith
  have hmN : 165 ≤ m := by exact_mod_cast (show (165 : ℝ) ≤ m by linarith)
  have hl : 3*h+3 ≤ m := by dsimp [h]; omega
  have hcastLo : 200*(h : ℝ) ≤ 11*(m : ℝ) := by
    exact_mod_cast (show 200*h ≤ 11*m by dsimp [h]; omega)
  have hcastHi : 11*(m : ℝ) ≤ 200*((h : ℝ)+1) := by
    exact_mod_cast (show 11*m ≤ 200*(h+1) by dsimp [h]; omega)
  have hL : 0 < L := by dsimp [L]; omega
  have hReal : (L : ℝ) = (m : ℝ)-1-2*(h : ℝ) := by
    dsimp [L]
    rw [Nat.cast_sub (by omega : 2*h ≤ m-1),Nat.cast_sub (by omega : 1 ≤ m)]
    push_cast
    rfl
  exact ⟨hl,hL,by linarith,by linarith,by linarith⟩

theorem center_short_log_coefficient {n m : ℕ} (hn : 1220000 ≤ n)
    (hm : centerMinimumSize n ≤ (m : ℝ)) (hmt : m ≤ centerShortFamily n) :
    let h := 11*m/200
    let L := ((m-1-2*h : ℕ) : ℝ)
    (3+Real.log 2+2*Real.log ((centerShortFamily n : ℝ)/L))/L+
      ((h : ℝ)+2)/L^2 ≤ (203/20)/(m : ℝ) := by
  dsimp only
  let h := 11*m/200
  let L := ((m-1-2*h : ℕ) : ℝ)
  let k : ℝ := 883/1000
  obtain ⟨_,_,hL,hh,_⟩ := center_short_floor_bounds hn hm
  change k*(m : ℝ) ≤ L at hL
  change (h : ℝ) ≤ (11/200)*(m : ℝ) at hh
  obtain ⟨hx,_⟩ := center_scale_spec hn
  let x := centerScale n
  change 1 ≤ x at hx
  have hxpos : 0 < x := by linarith
  have hp : 1 ≤ x^14 := one_le_pow₀ hx
  have hmR : (331/2 : ℝ) ≤ m := by
    change (331/2)*x^14 ≤ (m : ℝ) at hm
    linarith
  have hmpos : 0 < (m : ℝ) := by linarith
  have hk : 0 < k := by norm_num [k]
  have hLpos := (mul_pos hk hmpos).trans_le hL
  have hT := (ceil_scaled (k := 9) hx (show 0 ≤ (1948 : ℝ) by norm_num)).2
  norm_num at hT
  change (centerShortFamily n : ℝ) ≤ 1949*x^9 at hT
  have hLm := (mul_le_mul_of_nonneg_left hm hk.le).trans hL
  change k*((331/2)*x^14) ≤ L at hLm
  have hratio : (centerShortFamily n : ℝ)/L ≤ 1949/(k*(331/2)) := by
    have hlo : 0 < (k*(331/2))*x^14 := by positivity
    have hb := div_le_div_of_nonneg_right hT hLpos.le
    have hc := div_le_div_of_nonneg_left (show 0 ≤ (1949 : ℝ)*x^9 by positivity) hlo
      (show (k*(331/2))*x^14 ≤ L by linarith only [hLm])
    exact hb.trans (hc.trans
      (scaled_ratio hx (by norm_num) (by positivity) (show 9 ≤ 14 by decide)))
  have hlog₂ : Real.log 2 ≤ (694/1000 : ℝ) := by
    have hl := log_bound_by_finite_exp (a := 2) (b := 694/1000) (by norm_num) (by norm_num)
      (by decide +kernel)
    norm_num at hl ⊢
    exact hl
  have hlogₜ : Real.log (1949/(k*(331/2))) ≤ (2592/1000 : ℝ) := by
    have hl := log_bound_by_finite_exp (a := 1949/((883/1000)*(331/2))) (b := 2592/1000)
      (by norm_num) (by norm_num) (by decide +kernel)
    dsimp [k]
    norm_num at hl ⊢
    exact hl
  have htpos : 0 < (centerShortFamily n : ℝ) :=
    hmpos.trans_le (by exact_mod_cast hmt)
  have hlog := (Real.log_le_log (div_pos htpos hLpos) hratio).trans hlogₜ
  have hfirst : (3+Real.log 2+2*Real.log ((centerShortFamily n : ℝ)/L))/L ≤
      (3+694/1000+2*(2592/1000))/(k*m) := by
    exact (div_le_div_of_nonneg_right (by linarith only [hlog₂,hlog]) hLpos.le).trans
      (div_le_div_of_nonneg_left (by norm_num) (mul_pos hk hmpos) hL)
  have hsq := pow_le_pow_left₀ (mul_nonneg hk.le hmpos.le) hL 2
  have hsecond : ((h : ℝ)+2)/L^2 ≤ ((11/200+2/(331/2))*(m : ℝ))/(k*(m : ℝ))^2 := by
    have ha : (h : ℝ)+2 ≤ (11/200+2/(331/2))*(m : ℝ) := by linarith only [hh,hmR]
    exact (div_le_div_of_nonneg_right ha (sq_nonneg L)).trans
      (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (mul_pos hk hmpos)) hsq)
  have hsum := add_le_add hfirst hsecond
  have he : (3+694/1000+2*(2592/1000))/(k*(m : ℝ))+
      ((11/200+2/(331/2))*(m : ℝ))/(k*(m : ℝ))^2 =
      ((3+694/1000+2*(2592/1000))/k+(11/200+2/(331/2))/k^2)/(m : ℝ) := by
    field_simp <;> ring
  rw [he] at hsum
  exact hsum.trans (div_le_div_of_nonneg_right (by norm_num [k]) hmpos.le)

#print axioms center_short_floor_bounds
#print axioms center_short_log_coefficient


noncomputable def centerShortBudget (n m : ℕ) : ℝ :=
  let h := 11*m/200
  let L := ((m-1-2*h : ℕ) : ℝ)
  let t := centerShortFamily n
  let v := centerShortAvoider n
  (m : ℝ)*n*centerShortExceptions n+(m : ℝ)*v*n/((h : ℝ)+1)+
    (n : ℝ)^2/L*(3+Real.log 2+2*Real.log ((t : ℝ)/L))+
    ((h : ℝ)+2)*n^2/L^2+(h : ℝ)*n/L*(harmonic n : ℝ)

theorem center_short_budget_margin {n m : ℕ} (hn : 1220000 ≤ n)
    (hm : centerMinimumSize n ≤ (m : ℝ)) (hmv : m ≤ centerShortAvoider n) :
    centerShortBudget n m ≤ (3/40)*(n : ℝ)^2 := by
  let h := 11*m/200
  let L := ((m-1-2*h : ℕ) : ℝ)
  let N : ℝ := n
  have hN : 0 < N := by dsimp [N]; exact_mod_cast (show 0 < n by omega)
  have hmpos : 0 < (m : ℝ) := by
    obtain ⟨hx,_⟩ := center_scale_spec hn
    exact (show 0 < centerMinimumSize n by unfold centerMinimumSize; positivity).trans_le hm
  obtain ⟨_,hL₀,hL,hh,hh'⟩ := center_short_floor_bounds hn hm
  have hLpos : 0 < L := by
    dsimp [L,h]
    exact_mod_cast hL₀
  have hmT : m ≤ centerShortFamily n :=
    hmv.trans (center_uniform_bootstrap_margins hn).2.2.2.1
  have hcoeff := center_short_log_coefficient hn hm hmT
  dsimp only at hcoeff
  change (3+Real.log 2+2*Real.log ((centerShortFamily n : ℝ)/L))/L+
    ((h : ℝ)+2)/L^2 ≤ _ at hcoeff
  have hcount := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg N)
  have hv : (m : ℝ)*(centerShortAvoider n : ℝ)*N/((h : ℝ)+1) ≤
      ((centerShortAvoider n : ℝ)/((11/200)*N))*N^2 := by
    have hbase : 0 < (11/200 : ℝ)*m := by positivity
    have hp := div_le_div_of_nonneg_left
      (show 0 ≤ (m : ℝ)*(centerShortAvoider n : ℝ)*N by positivity) hbase hh'
    convert hp using 1
    field_simp <;> ring
  have hhL : (h : ℝ)/L ≤ (11/200)/(883/1000) := by
    have hp : 0 < (883/1000 : ℝ)*m := by positivity
    have ht := (div_le_div_of_nonneg_right hh hLpos.le).trans
      (div_le_div_of_nonneg_left (show 0 ≤ (11/200 : ℝ)*m by positivity) hp hL)
    convert ht using 1
    field_simp <;> ring
  have hlog0 : 0 ≤ 1+Real.log n := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    linarith only [Real.log_nonneg hn']
  have hH := harmonic_le_one_add_log n
  have hH0 : 0 ≤ (harmonic n : ℝ) := by
    simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    positivity
  have hH' := mul_le_mul hhL hH hH0 (show 0 ≤ (11/200 : ℝ)/(883/1000) by norm_num)
  have hH'' := mul_le_mul_of_nonneg_right hH' hN.le
  have hmain := mul_le_mul_of_nonneg_right (center_short_normalized_margin hn hm hmv) (sq_nonneg N)
  change ((m : ℝ)*centerShortExceptions n/N+(203/20)/(m : ℝ)+
    (centerShortAvoider n : ℝ)/((11/200)*N)+
    (11/200)*(1+Real.log n)/((883/1000)*N))*N^2 ≤ _ at hmain
  have he : (m : ℝ)*centerShortExceptions n/N*N^2 = (m : ℝ)*N*centerShortExceptions n := by
    field_simp <;> ring
  have he' : (11/200 : ℝ)*(1+Real.log n)/((883/1000)*N)*N^2 =
      (11/200)/(883/1000)*(1+Real.log n)*N := by field_simp <;> ring
  simp only [add_mul,he,he'] at hmain
  rw [add_mul] at hcount
  unfold centerShortBudget
  dsimp only
  change (m : ℝ)*N*centerShortExceptions n+(m : ℝ)*centerShortAvoider n*N/(↑h+1)+
    N^2/L*(3+Real.log 2+2*Real.log ((centerShortFamily n : ℝ)/L))+
    (↑h+2)*N^2/L^2+(h : ℝ)*N/L*(harmonic n : ℝ) ≤ (3/40)*N^2
  linarith only [hcount,hv,hH'',hmain,
    show (h : ℝ)/L*(harmonic n : ℝ)*N = (h : ℝ)*N/L*(harmonic n : ℝ) by ring,
    show (3+Real.log 2+2*Real.log ((centerShortFamily n : ℝ)/L))/L*N^2 =
      N^2/L*(3+Real.log 2+2*Real.log ((centerShortFamily n : ℝ)/L)) by ring,
    show ((h : ℝ)+2)/L^2*N^2 = ((h : ℝ)+2)*N^2/L^2 by ring]

#print axioms center_short_budget_margin

end Erdos272.Nonstarred
