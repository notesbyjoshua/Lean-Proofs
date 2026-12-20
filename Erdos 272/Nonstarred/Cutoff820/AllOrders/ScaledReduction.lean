import Nonstarred.Cutoff820.AllOrders.BridgeTests
import Nonstarred.Cutoff820.AllOrders.ScaledLow
import Nonstarred.Cutoff820.AllOrders.ScaledStock

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Scaled
open Finset
open scoped Classical
variable {n r s b : ℕ} {F : Finset (Finset ℕ)} {K : Finset ℕ}

def RowPrices : Prop :=
  ∀ A : Finset ℕ, 54 ≤ A.card → ¬ NonemptyAP A →
    9*A.card^2*min 5 (deficit A) ≤ 50*(intrinsic A).card

def Corrections (n : ℕ) : Prop :=
  ∀ g ∈ Ico 1 n, 20*bridgeCorrection 5 g ≤ n

theorem contacts (hn : 14400 ≤ n) (hF : Admissible n F) (hg : Corrections n)
    (hs : 400*s^2 < 729*n) (hrs : r ≤ s)
    (hr : (shortCore n F r).card ≤ 1) (he : shortCore n F s = ∅)
    (hk : K ∈ F) (hl : K.card ≤ r) (hb : 14400*r^2 < (b+1)^2*n) :
    (↑(∑ A ∈ crookedMembers F, min 5 (deficit A)) : ℝ) ≤ weight b * (n:ℝ)^2 := by
  have := small_ratio (by omega : 820 ≤ n) hs
  let v := fun _ : ℕ => n/20
  let f := correctedBudget n (bridgeCorrection 5) v
  have hw := clipped_total hF (bridge_all hF 5) v hr he (by omega) (by omega) hk hl
  have hgap : (∑ a ∈ gapCopies n, (bridgeCorrection 5 a.1 - n/20)) = 0 := by
    apply sum_eq_zero
    intro a ha
    have hh := hg a.1 (mem_product.mp (mem_filter.mp ha).1).1
    omega
  have step (m t : ℕ) (hm : m ≤ n) : f m t ≤ t*(n+n/20) := by
    unfold f correctedBudget gapPrice v
    rw [hgap,add_zero,Nat.mul_add]
    exact Nat.add_le_add_right ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left t (by omega))) _
  have total : contactTotal f n r s ≤ (s+r^2)*(n+n/20) := by
    rw [Nat.add_mul]
    refine Nat.add_le_add (step n s le_rfl) ?_
    have h := sum_le_sum (s := range (r-1)) fun i _ => step (n-1-i) (r-1) (by omega)
    rw [sum_const,smul_eq_mul,card_range,← mul_assoc] at h
    exact h.trans (Nat.mul_le_mul_right _ (by rw [sq]; exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)))
  have h₁ : 14400*(s+r^2) ≤ (162+(b+1)^2)*n := by
    rw [Nat.add_mul]
    have := scaled_size hn hs
    omega
  have h₂ : 20*(n+n/20) ≤ 21*n := by omega
  have h₃ := Nat.mul_le_mul h₁ h₂
  have ht := (Nat.cast_le (α := ℝ)).mpr (hw.trans total)
  have hu := (Nat.cast_le (α := ℝ)).mpr h₃
  push_cast at ht hu ⊢
  unfold weight
  nlinarith only [ht,hu]

theorem index (_hn : 14400 ≤ n) (hl : n < 16*(r-1)^2) :
    ∃ b : ℕ, 30 ≤ b ∧ b ≤ 120 ∧ b^2*n ≤ 14400*r^2 ∧
      (b < 120 → 14400*r^2 < (b+1)^2*n) := by
  let S := (Icc 30 120).filter fun b => b^2*n ≤ 14400*r^2
  have h₀ : 30 ∈ S := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,by decide⟩,?_⟩
    nlinarith only [hl,Nat.pow_le_pow_left (Nat.sub_le r 1) 2]
  let b := S.max' ⟨30,h₀⟩
  have hm : b ∈ S := max'_mem _ _
  obtain ⟨hh,he⟩ := mem_filter.mp hm
  obtain ⟨hb,hu⟩ := mem_Icc.mp hh
  refine ⟨b,hb,hu,he,?_⟩
  intro h
  by_contra! e
  have hs : b+1 ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,e⟩
  have hh : b+1 ≤ b := le_max' _ _ hs
  omega

theorem long_price (hp : RowPrices) (_hb : 30 ≤ b) (hu : b ≤ r)
    (hl : b^2*n ≤ 14400*r^2) (F : Finset (Finset ℕ)) :
    let E := (crookedMembers F).filter fun A => A.card < r
    let W := ∑ A ∈ crookedMembers F \ E, min 5 (deficit A)
    price b * (n:ℝ) * W ≤ ↑(∑ A ∈ crookedMembers F, (intrinsic A).card) := by
  intro E W
  by_cases hb : b < 54
  · rw [price,if_pos hb,zero_mul,zero_mul]
    exact Nat.cast_nonneg _
  have h54 : 54 ≤ b := by omega
  have row (A) (ha : A ∈ crookedMembers F \ E) :
      b^2*n*min 5 (deficit A) ≤ 80000*(intrinsic A).card := by
    obtain ⟨ha,he⟩ := mem_sdiff.mp ha
    have h : r ≤ A.card := le_of_not_gt fun e => he (mem_filter.mpr ⟨ha,e⟩)
    have hh := hp A (h54.trans (hu.trans h)) (mem_filter.mp ha).2
    have hq := hl.trans (Nat.mul_le_mul_left 14400 (Nat.pow_le_pow_left h 2))
    nlinarith only [Nat.mul_le_mul_right (min 5 (deficit A)) hq,hh]
  have hs := sum_le_sum row
  rw [← mul_sum,← mul_sum] at hs
  have ht : b^2*n*W ≤ 80000*(∑ A ∈ crookedMembers F, (intrinsic A).card) :=
    hs.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset sdiff_subset))
  have hr := (Nat.cast_le (α := ℝ)).mpr ht
  push_cast at hr ⊢
  rw [price,if_neg hb]
  linarith only [hr]

theorem normalized {C P W I : ℕ} (hn : 14400 ≤ n) (hb : 30 ≤ b) (hu : b ≤ 120)
    (hc : 5*(C:ℝ) ≤ W+5*(n:ℝ)+4*((n:ℝ)^2*low b))
    (hw : b < 120 → (W:ℝ) ≤ weight b*(n:ℝ)^2)
    (hp : price b * (n:ℝ)*W ≤ I)
    (hi : (I:ℝ)+9/10*n*P ≤ stock*(n:ℝ)^3) :
    (C:ℝ)/(n:ℝ)^2 + (P:ℝ)/(n:ℝ)^2 < 3378/10000 := by
  have h₁ : (14400:ℝ) ≤ n := by exact_mod_cast hn
  have h₀ : (0:ℝ) < n := by linarith
  have hd : 5*((C:ℝ)/(n:ℝ)^2)-5/14400-4*low b ≤ (W:ℝ)/(n:ℝ)^2 := by
    rw [le_div_iff₀ (by positivity),sub_mul,sub_mul,mul_assoc,div_mul_cancel₀ _ (by positivity)]
    nlinarith only [hc,mul_le_mul_of_nonneg_left h₁ h₀.le]
  apply comparison hb hu
  · refine (add_le_add (mul_le_mul_of_nonneg_left hd
      (show 0 ≤ price b by unfold price; split <;> positivity)) le_rfl).trans ?_
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ h₀
    nlinarith only [hp,hi]
  · exact fun h => hd.trans ((div_le_iff₀ (by positivity)).mpr (hw h))

theorem upper (hn : 14400 ≤ n) (hp : RowPrices) (hg : Corrections n)
    (hF : Admissible n F) : F.card ≤ n.choose 2+1 := by
  by_contra! hbig
  obtain ⟨r,s,c,W,h6,hrs,hs,hr,hfirst,he,_,_,_,_,hmin,_,_,_,_,_,_,_,_,hlarge⟩ :=
    small_obstruction (by omega) hF hbig
  obtain ⟨b,hb,hu,hl,hnext⟩ := index hn (hlarge hn).1
  have hbr : b ≤ r := by
    by_contra! e
    nlinarith only [hl,Nat.mul_le_mul_left (b^2) hn,Nat.pow_lt_pow_left e (by decide : 2 ≠ 0)]
  let C := crookedMembers F
  let E := C.filter fun A => A.card < r
  let S := C \ E
  have sub : E ⊆ C := filter_subset _ _
  have hf : E ⊆ F := sub.trans (filter_subset _ _)
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (hfirst (r-1) (by omega))
  have pair (A) (ha : A ∈ E) : x ∈ A ∧ y ∈ A := by
    have h : A.card < r := (mem_filter.mp ha).2
    exact ⟨(mem_shortCore.mp hx).2 A (hf ha) (by omega),
      (mem_shortCore.mp hy).2 A (hf ha) (by omega)⟩
  have hc := jain_pair hF sub hxy pair (on_board hF sub)
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  have hK : ∃ K ∈ F, K.card ≤ r := by
    by_contra! h
    have hsub : Icc 1 n ⊆ shortCore n F r := fun t ht =>
      mem_shortCore.mpr ⟨ht,fun A ha he' => (not_le_of_gt (h A ha) he').elim⟩
    have := (card_le_card hsub).trans hr
    rw [Nat.card_Icc,Nat.add_sub_cancel] at this
    omega
  obtain ⟨K,hk,hk'⟩ := hK
  let M := ∑ A ∈ S, min 5 (deficit A)
  have hM : 5*C.card ≤ M+5*n+4*lowCount F E 4 := by
    have row (A) (ha : A ∈ S) : 5 ≤ min 5 (deficit A) + 4*(if deficit A ≤ 4 then 1 else 0) := by
      have hd := (fee_lower (mem_filter.mp (mem_sdiff.mp ha).1).2 (le_refl 2)
        (row_min hF A (mem_filter.mp (mem_sdiff.mp ha).1).1) 5).1
      split <;> omega
    have ht := sum_le_sum row
    rw [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum,sum_boole,Nat.cast_id] at ht
    change S.card * 5 ≤ M + 4*lowCount F E 4 at ht
    have eq : S.card + E.card = C.card := card_sdiff_add_card_eq_card sub
    omega
  have hs' := lt_of_le_of_lt (Nat.mul_le_mul_left 400 (Nat.pow_le_pow_left hrs 2)) hs
  have hlow : (lowCount F E 4:ℝ) ≤ (n:ℝ)^2*low b := scaled_low hn hF hb (by omega) hl hs'
  have hMR := (Nat.cast_le (α := ℝ)).mpr hM
  push_cast at hMR
  apply not_le_of_gt hbig
  apply finish hn hF hmin
  apply normalized (W := M) hn hb hu _ _ (long_price hp hb hbr hl F) (occupied_scaled hn hF)
  · change 5*(C.card:ℝ) ≤ _
    linarith only [hMR,hlow]
  · intro h
    have ht : M ≤ ∑ A ∈ C, min 5 (deficit A) := sum_le_sum_of_subset sdiff_subset
    exact (Nat.cast_le.mpr ht).trans (contacts hn hF hg hs hrs hr he hk hk' (hnext h))

#print axioms contacts
#print axioms index
#print axioms long_price
#print axioms normalized
#print axioms upper
end Erdos272.Nonstarred.Cutoff820.AllOrders.Scaled
