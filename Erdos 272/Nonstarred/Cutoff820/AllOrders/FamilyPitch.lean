import Nonstarred.Cutoff820.AllOrders.SafePacking
import Nonstarred.Cutoff820.AllOrders.SievePitch
namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Primitive
open Finset
open scoped Classical

variable {n c d Z : ℕ} {F : Finset (Finset ℕ)}

def Pivot (F : Finset (Finset ℕ)) (v : ℕ) :=
  ∀ A ∈ F, ∃ x ∈ A, ∃ y ∈ A, x ≤ v ∧ v ≤ y

noncomputable def positiveQ (n c : ℕ) (F : Finset (Finset ℕ)) :=
  (enclosures F (noncentralGround n c) c).filter (fun e => ∀ x ∈ e, c < x)

theorem positive_spec (hp : Pivot F (c+Z)) :
    PivotEnclosures F (positiveQ n c F) c Z := by
  intro e he
  obtain ⟨he,hpos⟩ := mem_filter.mp he
  obtain ⟨_,s,t,l,r,eq,hi,hsl,hrt⟩ := mem_filter.mp he
  obtain ⟨x,hx,y,hy,h₁,h₂⟩ := hp _ hi.1
  exact ⟨s,t,l,r,eq,hi.1,hpos s (by rw [eq]; simp),hsl,
    (mem_Icc.mp hx).1.trans h₁,h₂.trans (mem_Icc.mp hy).2,hrt⟩

theorem cell_extent (hF : Admissible n F) (hp : Pivot F (c+Z)) (hd : 0 < d)
    {p : ℕ × ℕ} (h : p ∈ apCells n c F d) :
    3 ≤ p.1+p.2 ∧ 1+p.1*d ≤ c ∧ c+p.2*d ≤ n ∧ cutIndex Z d ≤ p.2 := by
  obtain ⟨_,hs,hc,ha⟩ := mem_filter.mp h
  have ends (j : ℕ) (hj : j ≤ p.1+p.2) :=
    hF.1.1.1 _ ha _ (mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩)
  have hl := (ends 0 (Nat.zero_le _)).1
  have hr := (ends _ le_rfl).2
  rw [Nat.add_mul] at hr
  obtain ⟨_,_,y,hy,_,hzy⟩ := hp _ ha
  obtain ⟨j,hj,he⟩ := mem_image.mp hy
  have hle := Nat.mul_le_mul_right d (Nat.le_of_lt_succ (mem_range.mp hj))
  rw [Nat.add_mul] at hle
  rw [cut_iff hd,mul_comm d p.2]
  exact ⟨hs,by omega,by omega,by omega⟩

theorem arms (hF : Admissible n F) (hp : Pivot F (c+Z)) (hd : 0 < d)
    (hne : (apCells n c F d).Nonempty) :
    ∃ a b, 3 ≤ a+b ∧ a+b ≤ (n-1)/d ∧ cutIndex Z d ≤ b ∧
      apCells n c F d ⊆ slots a b (cutIndex Z d) ∧
      (∃ y, (a,y) ∈ apCells n c F d) ∧ (∃ x, (x,b) ∈ apCells n c F d) := by
  obtain ⟨⟨a,y⟩,ha,ha'⟩ := exists_max_image (apCells n c F d) Prod.fst hne
  obtain ⟨⟨x,b⟩,hb,hb'⟩ := exists_max_image (apCells n c F d) Prod.snd hne
  obtain ⟨hs,hl,_,_⟩ := cell_extent hF hp hd ha
  obtain ⟨_,_,hr,hw⟩ := cell_extent hF hp hd hb
  have hy : y ≤ b := hb' _ ha
  simp only at hs hl hr
  refine ⟨a,b,by omega,?_,hw,?_,⟨y,ha⟩,⟨x,hb⟩⟩
  · rw [Nat.le_div_iff_mul_le hd,Nat.add_mul]
    omega
  · intro p h
    obtain ⟨h₁,_,_,h₂⟩ := cell_extent hF hp hd h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,ha' _ h⟩,
      mem_Icc.mpr ⟨h₂,hb' _ h⟩⟩,h₁⟩

#print axioms arms
end Erdos272.Nonstarred.Cutoff820.AllOrders.Primitive

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Primitive
open Finset
open scoped Classical

variable {n c d Z l : ℕ} {F : Finset (Finset ℕ)} {z : ℝ} {p : ℕ → ℕ}

def Prefix (z : ℝ) (l : ℕ) (p : ℕ → ℕ) :=
  ∀ a b w : ℕ, 3 ≤ a+b → a+b ≤ 1599 → w ≤ b → z*((a : ℝ)+b) ≤ w →
    100*(slots a b w).card ≤ l*fullPairs a b w + p (a+b)

theorem grid_excess {a b w : ℕ} {G : Grid} {P : Finset (ℤ × ℤ)}
    (hsize : 3 ≤ a+b) (hw : w ≤ b) (hz : z*((a : ℝ)+b) ≤ w)
    (hl : l ≤ 100) (ht : tailOK z ((l : ℝ)/100)) (hp : Prefix z l p)
    (hg : G ⊆ slots a b w) (ha : ∃ y, (a,y) ∈ G) (hb : ∃ x, (x,b) ∈ G)
    (hc : lineCovers G P) :
    100*G.card ≤ l*(usable w P).card + p (min 1599 (a+b)) := by
  have hle := Nat.mul_le_mul_left l (grid_supply (w := w) ha hb hc)
  by_cases hs : a+b ≤ 1599
  · rw [min_eq_right hs]
    have h₁ := hp a b w hsize hs hw hz
    have h₂ := Nat.mul_le_mul_left l (completion hw hg ha)
    have h₄ := card_le_card hg
    have h₅ := Nat.mul_le_mul hl (show (slots a b w).card - G.card ≤
      (slots a b w).card - G.card from le_rfl)
    rw [Nat.mul_sub,Nat.mul_sub] at h₅
    rw [Nat.mul_add,Nat.mul_add] at h₂
    omega
  · have hl' : (l : ℝ) ≤ 100 := by exact_mod_cast hl
    have h := grid_tail hw hz (by positivity) (by linarith) (by omega) ht hg ha
    have h' : 100*G.card ≤ l*actual a b w G := by
      exact_mod_cast (show 100*(G.card : ℝ) ≤ (l : ℝ)*actual a b w G by linarith)
    omega

theorem per_pitch (hF : Admissible n F) (hv : Pivot F (c+Z)) (hd : 0 < d)
    (hz : 0 ≤ z) (hz' : z*↑(n-1 : ℕ) ≤ Z) (hl : l ≤ 100)
    (ht : tailOK z ((l : ℝ)/100)) (hp : Prefix z l p) (hm : Monotone p) :
    100*(apCells n c F d).card ≤ l*(usable (cutIndex Z d) (apSlots n c F d)).card +
      p (min 1599 ((n-1)/d)) := by
  by_cases he : (apCells n c F d).Nonempty
  · obtain ⟨a,b,hs,hh,hw,hg,ha,hb⟩ := arms hF hv hd he
    have hc := (cut_iff hd Z (cutIndex Z d)).mp le_rfl
    have h₁ : ((a : ℝ)+b)*d ≤ ↑(n-1 : ℕ) := by
      exact_mod_cast (Nat.le_div_iff_mul_le hd).mp hh
    have h₂ : (Z : ℝ) ≤ (d : ℝ)*cutIndex Z d := by exact_mod_cast hc
    have hz₁ : z*((a : ℝ)+b) ≤ cutIndex Z d := by
      apply (mul_le_mul_iff_of_pos_right (show (0 : ℝ) < d by exact_mod_cast hd)).mp
      rw [mul_assoc,mul_comm (cutIndex Z d : ℝ)]
      exact (mul_le_mul_of_nonneg_left h₁ hz).trans (hz'.trans h₂)
    exact (grid_excess hs hw hz₁ hl ht hp hg ha hb (apSlots_cover n c F d)).trans
      (Nat.add_le_add_left (hm (min_le_min le_rfl hh)) _)
  · rw [not_nonempty_iff_eq_empty.mp he,card_empty,mul_zero]
    exact Nat.zero_le _


theorem slot_excess {scale K : ℕ} {q : ℕ → ℕ}
    (hn : 1 ≤ n) (hF : Admissible n F) (hv : Pivot F (c+Z))
    (hz : 0 ≤ z) (hz' : z*↑(n-1 : ℕ) ≤ Z) (hl : l ≤ 100)
    (ht : tailOK z ((l : ℝ)/100)) (hp : Prefix z l p) (hm : Monotone p)
    (hzero : p 0 = 0) (hround : ∀ h ∈ Icc 1 1599, scale*(p h-p (h-1)) ≤ h*q h)
    (hK : ∑ h ∈ Icc 1 1599, q h ≤ K) :
    scale*(100*(rootedAPs F c).card) ≤
      scale*(l*(∑ d ∈ apSteps n, (usable (cutIndex Z d) (apSlots n c F d)).card)) + (n-1)*K := by
  let D := fun d => (usable (cutIndex Z d) (apSlots n c F d)).card
  let E := fun d => 100*(apCells n c F d).card - l*D d
  have bound (d) (hd : 1 ≤ d) : E d ≤ p (min 1599 ((n-1)/d)) := by
    have h := per_pitch hF hv hd hz hz' hl ht hp hm
    unfold E D
    omega
  have he := pitch_rounded (N := n-1) E p q hm hzero
    (fun d h => bound d (mem_Icc.mp h).1) hround hK
  have hen : E n = 0 := by
    have h := bound n hn
    rw [Nat.div_eq_of_lt (by omega : n-1 < n),min_eq_right (Nat.zero_le _),hzero] at h
    omega
  have hsum : (∑ d ∈ apSteps n, E d) = ∑ d ∈ Icc 1 (n-1), E d := by
    have hs : apSteps n = insert n (Icc 1 (n-1)) := by
      ext i
      simp only [apSteps,mem_insert,mem_Icc]
      omega
    rw [hs,sum_insert (by simp only [mem_Icc]; omega),hen,zero_add]
  have htot := sum_le_sum (s := apSteps n) (fun d _ =>
    show 100*(apCells n c F d).card ≤ l*D d + E d by unfold E; omega)
  rw [sum_add_distrib,← mul_sum,← mul_sum,hsum] at htot
  have h := (Nat.mul_le_mul_left 100 (global_ap_demand (c := c) hF)).trans
    htot
  have hs := Nat.mul_le_mul_left scale h
  rw [Nat.mul_add] at hs
  exact hs.trans (Nat.add_le_add_left he _)

theorem family_excess {scale K : ℕ} {q : ℕ → ℕ}
    (hn : 1 ≤ n) (hF : Admissible n F) (hv : Pivot F (c+Z))
    (hz : 0 ≤ z) (hz' : z*↑(n-1 : ℕ) ≤ Z) (hl : l ≤ 100)
    (ht : tailOK z ((l : ℝ)/100)) (hp : Prefix z l p) (hm : Monotone p)
    (hzero : p 0 = 0) (hround : ∀ h ∈ Icc 1 1599, scale*(p h-p (h-1)) ≤ h*q h)
    (hK : ∑ h ∈ Icc 1 1599, q h ≤ K) :
    scale*(100*(rootedAPs F c).card) ≤
      scale*(l*(coveredPairs n c F \ positiveQ n c F).card) + (n-1)*K := by
  have h := slot_excess hn hF hv hz hz' hl ht hp hm hzero hround hK
  exact h.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left scale (Nat.mul_le_mul_left l (safe_packing hF (positive_spec hv)))) _)

#print axioms slot_excess
#print axioms family_excess

#print axioms per_pitch
end Erdos272.Nonstarred.Cutoff820.AllOrders.Primitive
