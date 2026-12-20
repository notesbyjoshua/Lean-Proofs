import Nonstarred.Cutoff820.AllOrders.ReferenceStock

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Reference
open Finset

/-- Closed intervals for the scaled omitter length, left distance and displacement. -/
structure Box where
  a : ℝ
  b : ℝ
  l : ℝ
  r : ℝ
  i : ℝ
  j : ℝ

def Covers (B : Box) (L Z s : ℝ) : Prop :=
  B.a ≤ s ∧ s ≤ B.b ∧ B.l ≤ L ∧ L ≤ B.r ∧ B.i ≤ Z ∧ Z ≤ B.j

noncomputable def upperA (B : Box) (d : ℕ) :=
  let M := (819-B.l)/d+1
  let w := projectHalf M (B.i/d) (B.j/d)
  stockArea w (M-w) B.a

noncomputable def upperS (B : Box) (odd : Bool) (d : ℕ) :=
  if d = 2 ∧ odd = false then 0 else balanced 819 B.a d

noncomputable def upperX (B : Box) :=
  let x := projectHalf (819-B.i) B.l B.r
  x*(819-B.i-x)

noncomputable def upperQ (B : Box) :=
  let w := projectHalf (819-B.l) B.i B.j
  min (4*(stockArea w (819-B.l-w) (B.a+1/2) - 1/8)) (squarePos (819-B.b-B.l))

variable {B : Box} {L Z s : ℝ}

theorem aligned_box (hz : 0 ≤ Z) (hb : L+Z ≤ 819) (ha : 1 ≤ B.a)
    (hc : Covers B L Z s) (d : ℕ) :
    aligned 819 L Z s d ≤ upperA B d := by
  obtain ⟨ha',_,hl,_,hi,hj⟩ := hc
  have hp : 0 ≤ 819-L-Z := by linarith
  have hd : (0:ℝ) ≤ d := by positivity
  unfold aligned upperA
  dsimp only
  refine (stock_antitone (by positivity) (by positivity) (by linarith : 1/2 ≤ B.a) ha').trans ?_
  refine stock_clamp (by positivity) ?_ (div_le_div_of_nonneg_right hi hd)
    (div_le_div_of_nonneg_right hj hd) _
  rw [← add_assoc,← add_div]
  exact add_le_add (div_le_div_of_nonneg_right (by linarith) hd) le_rfl

theorem enclosure_box (hz : 0 ≤ Z) (hb : L+Z ≤ 819) (ha : 1 ≤ B.a)
    (hc : Covers B L Z s) (h₀ : 0 ≤ B.l) (hu : B.b ≤ 819) :
    enclosureCost 819 L Z s - 2*(819-s)^2 ≤ upperQ B - 2*(819-B.b)^2 := by
  obtain ⟨ha',hb',hl,_,hi,hj⟩ := hc
  unfold enclosureCost upperQ
  dsimp only
  have cross (x y z w : ℝ) (h : x+w ≤ z+y) : x-y ≤ z-w := by linarith
  apply cross
  have hd : 0 ≤ 2*(819-s)^2-2*(819-B.b)^2 := by
    have h := pow_le_pow_left₀ (show 0 ≤ (819:ℝ)-B.b by linarith)
      (show 819-B.b ≤ 819-s by linarith) 2
    linarith
  have mini (x y z : ℝ) : min x y + z = min (x+z) (y+z) := by
    rcases le_total x y with h|h
    · rw [min_eq_left h,min_eq_left (show x+z ≤ y+z by linarith)]
    · rw [min_eq_right h,min_eq_right (show y+z ≤ x+z by linarith)]
  rw [mini,mini]
  apply min_le_min
  · have h := (stock_antitone hz (show 0 ≤ 819-L-Z by linarith)
        (show 1/2 ≤ B.a+1/2 by linarith) (show B.a+1/2 ≤ s+1/2 by linarith)).trans
        (stock_clamp hz (show Z+(819-L-Z) ≤ 819-B.l by linarith) hi hj _)
    have hh : stockArea Z (819-L-Z) (s+1/2) =
        (squarePos (819-L-s) - squarePos (Z-s) - squarePos (819-L-Z-s))/2 + 1/8 := by
      unfold stockArea
      rw [show Z+(819-L-Z)-(s+1/2)+1/2=819-L-s by ring,
        show Z-(s+1/2)+1/2=Z-s by ring,show 819-L-Z-(s+1/2)+1/2=819-L-Z-s by ring]
    rw [hh] at h
    linarith only [h,hd]
  · unfold squarePos
    let w := max (819-B.b-B.l) 0
    have hw : w ≤ 819-B.b := max_le (by linarith) (by linarith)
    have h₁ : 819-B.b-B.l ≤ w := le_max_left _ _
    have h₂ : 0 ≤ w := le_max_right _ _
    have h₃ : max (819-s-L) 0 ≤ w + (B.b-s) := max_le (by linarith) (by linarith)
    have h₄ := pow_le_pow_left₀ (le_max_right _ _) h₃ 2
    have h₅ := mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hb')
    change _ ≤ w^2 + _
    nlinarith only [h₄,h₅,hd]

theorem stock_boxes (hz : 0 ≤ Z) (hb : L+Z ≤ 819) (ha : 1 ≤ B.a)
    (hc : Covers B L Z s) (odd : Bool) :
    (∑ d ∈ Icc 2 11, off 819 L Z s odd d) ≤
      ∑ d ∈ Icc 2 11, max (upperA B d) (upperS B odd d) := by
  apply sum_le_sum
  intro d _
  unfold off upperS
  apply max_le_max (aligned_box hz hb ha hc d)
  split
  · exact le_rfl
  · unfold balanced
    dsimp only
    exact stock_antitone (by positivity) (by positivity) (by linarith) hc.1

theorem first_box (hl : 0 ≤ L) (hz : 0 ≤ Z) (hb : L+Z ≤ 819) (ha : 1 ≤ B.a)
    (hc : Covers B L Z s) (hu : B.b ≤ 819) (odd : Bool) :
    firstExcess 819 s (L*(819-L-Z))
      (∑ d ∈ Icc 1 11, extra 819 L Z s (L*(819-L-Z)) odd d) ≤
    firstExcess 819 B.b (upperX B)
      (upperA B 1 + ∑ d ∈ Icc 2 11, max (upperA B d) (upperS B odd d - upperX B/(d:ℝ)^2)) := by
  let X := L*(819-L-Z)
  have hX : X ≤ upperX B :=
    product_clamp hl (show L+(819-L-Z) ≤ 819-B.i by linarith [hc.2.2.2.2.1]) hc.2.2.1 hc.2.2.2.1
  have hd : (∑ d ∈ Icc 2 11, extra 819 L Z s X odd d) ≤
      ∑ d ∈ Icc 2 11, max (upperA B d) (upperS B odd d - X/(d:ℝ)^2) := by
    apply sum_le_sum
    intro d _
    unfold extra upperS
    split
    · exact le_max_of_le_left (aligned_box hz hb ha hc d)
    · next h =>
      rw [if_neg (fun he => h (Or.inr he))]
      apply max_le_max (aligned_box hz hb ha hc d)
      refine sub_le_sub ?_ le_rfl
      unfold balanced
      dsimp only
      exact stock_antitone (by positivity) (by positivity) (by linarith) hc.1
  have hw := (add_le_add (le_refl (329/200*X)) hd).trans
    (joint_product_mono (Icc 2 11) (Subset.refl _) hX (upperA B) (upperS B odd))
  have h₁ : extra 819 L Z s X odd 1 ≤ upperA B 1 := by
    rw [extra,if_pos (Or.inl rfl)]
    exact aligned_box hz hb ha hc 1
  have h₂ := mul_nonneg (sub_nonneg.mpr hc.2.1) (show 0 ≤ 2*819-B.b-s by linarith [hc.2.1])
  unfold firstExcess
  rw [show Icc 1 11 = insert 1 (Icc 2 11 : Finset ℕ) by decide,sum_insert (by decide)]
  unfold X at hw h₁
  linarith only [hw,h₁,h₂]

theorem second_box (hz : 0 ≤ Z) (hb : L+Z ≤ 819) (ha : 1 ≤ B.a)
    (hc : Covers B L Z s) (h₀ : 0 ≤ B.l) (hu : B.b ≤ 819) (odd : Bool)
    {t v : ℝ} (ht : 0 ≤ t) (hv : 0 ≤ v) (K : ℝ) :
    secondExcess 819 L s (enclosureCost 819 L Z s)
      (∑ d ∈ Icc 2 11, off 819 L Z s odd d) t K v ≤
    secondExcess 819 B.l B.b (upperQ B)
      (∑ d ∈ Icc 2 11, max (upperA B d) (upperS B odd d)) t K v := by
  have he := mul_le_mul_of_nonneg_left (enclosure_box hz hb ha hc h₀ hu) ht
  have hl := hc.2.2.1
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (show 0 ≤ 819-L by linarith)
    (show 819-L ≤ 819-B.l by linarith) 2) hv
  unfold secondExcess
  linarith only [stock_boxes hz hb ha hc odd,he,hl,hp]

#print axioms second_box
#print axioms enclosure_box
#print axioms stock_boxes
#print axioms first_box
end Erdos272.Nonstarred.Cutoff820.AllOrders.Reference
