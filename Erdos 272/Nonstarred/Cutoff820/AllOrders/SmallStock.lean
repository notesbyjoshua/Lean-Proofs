import Nonstarred.Cutoff820.AllOrders.SmallChecks
import Nonstarred.Cutoff820.AllOrders.StockLengths
import Nonstarred.Cutoff820.AllOrders.AnchorSlots

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset DenseChecks SmallChecks
open scoped Classical

variable {n d : ℕ} {F S : Finset (Finset ℕ)}

private theorem clipped_half (a : ℕ) :
    4*squarePos ((a:ℝ)/2 - 24) = ↑((a-48)^2 : ℕ) := by
  unfold squarePos
  rcases le_total 48 a with h|h
  · have hh : (48:ℝ) ≤ a := by exact_mod_cast h
    rw [max_eq_left (by linarith : 0 ≤ (a:ℝ)/2-24),Nat.cast_pow,Nat.cast_sub h]
    push_cast
    ring
  · have hh : (a:ℝ) ≤ 48 := by exact_mod_cast h
    rw [max_eq_right (by linarith : (a:ℝ)/2-24 ≤ 0),Nat.sub_eq_zero_of_le h]
    norm_num

theorem fixed24 (hn : 1 ≤ n) (hd : 0 < d)
    (hF : Admissible n F) (hSF : S ⊆ F)
    (hS : ∀ A ∈ S, 24 ≤ A.card ∧ APWithStep A d) :
    S.card ≤ cap24 n d := by
  obtain ⟨i,j,hij,hs⟩ := balanced_rectangle hn (by decide : 1 ≤ 24) hd hF hSF hS
  let m := (n-1)/d
  let H := (m:ℝ)/2+1
  have he : (i:ℝ)+j ≤ m := by exact_mod_cast hij
  have hh : (S.card:ℝ) ≤ stockArea H H 24 := by
    have h := stock_real (a := i+1) (b := j+1) (s := 24) hs
    push_cast at h
    exact h.trans (stock_balanced (by positivity) (by unfold H; linarith))
  have ha := clipped_half (2*m+5)
  have hb := clipped_half (m+3)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat] at ha
  rw [Nat.cast_add,Nat.cast_ofNat] at hb
  rw [show (2*(m:ℝ)+5)/2-24 = H+H-24+1/2 by unfold H; ring] at ha
  rw [show ((m:ℝ)+3)/2-24 = H-24+1/2 by unfold H; ring] at hb
  unfold stockArea at hh
  have hr : 8*(S.card:ℝ)+2*↑((m+3-48)^2 : ℕ) ≤ ↑((2*m+5-48)^2 : ℕ)+1 := by
    linarith only [ha,hb,hh]
  have hi : 8*S.card+2*(m+3-48)^2 ≤ (2*m+5-48)^2+1 := by exact_mod_cast hr
  change S.card ≤ ((2*m+5-48)^2+1-2*(m+3-48)^2)/8
  omega

theorem stock24 (hn : 1 ≤ n) (hF : Admissible n F) (hSF : S ⊆ F)
    (hS : ∀ A ∈ S, 24 ≤ A.card ∧ NonemptyAP A) :
    S.card ≤ addUp (cap24 n) ((n-1)/23) := by
  let D := Icc 1 ((n-1)/23)
  let G := fun d => S.filter (fun A => APWithStep A d)
  have sub : S ⊆ D.biUnion G := by
    intro A ha
    obtain ⟨hs,a,d,k,hd,hk,h⟩ := hS A ha
    have he : A = (range k).image (fun i => a+i*d) := by
      ext t
      simp only [h,mem_image,mem_range]
      exact exists_congr fun _ => and_congr_right fun _ => eq_comm
    have hl : 24 ≤ k := hs.trans (by rw [he]; exact card_image_le.trans_eq (card_range k))
    have hx := (hF.1.1.1 _ (hSF ha) _ ((h _).mpr ⟨0,hk,rfl⟩)).1
    have hy := (hF.1.1.1 _ (hSF ha) _ ((h _).mpr ⟨k-1,by omega,rfl⟩)).2
    have := Nat.mul_le_mul_right d (show 23 ≤ k-1 by omega)
    exact mem_biUnion.mpr ⟨d,mem_Icc.mpr ⟨hd,by omega⟩,mem_filter.mpr ⟨ha,a,k,hk,h⟩⟩
  have he (k : ℕ) : addUp (cap24 n) k = ∑ d ∈ Icc 1 k, cap24 n d := by
    induction k with
    | zero => simp [addUp]
    | succ k ih =>
      change addUp (cap24 n) k + cap24 n (k+1) = _
      rw [ih,show Icc 1 (k+1) = insert (k+1) (Icc 1 k) by
        ext; simp only [mem_Icc,mem_insert]; omega,sum_insert (by simp),add_comm]
  rw [he]
  refine ((card_le_card sub).trans card_biUnion_le).trans (sum_le_sum ?_)
  intro d hd
  exact fixed24 hn (mem_Icc.mp hd).1 hF ((filter_subset _ _).trans hSF)
    (fun A h => ⟨(hS A (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩)

theorem common24 (hn : 1 ≤ n) (hF : Admissible n F) (hSF : S ⊆ F)
    (hS : ∀ A ∈ S, NonemptyAP A) {u v : ℕ} (huv : u < v)
    (hp : ∀ A ∈ F, A.card < 24 → u ∈ A ∧ v ∈ A) :
    S.card ≤ addUp (cap24 n) ((n-1)/23) + 2024 := by
  let T := S.filter (fun A => 24 ≤ A.card)
  let R := S.filter (fun A => ¬ 24 ≤ A.card)
  have he : T.card + R.card = S.card := filter_card_add_filter_neg_card_eq_card _
  rw [← he]
  apply Nat.add_le_add
  · exact stock24 hn hF ((filter_subset _ _).trans hSF)
      (fun A h => ⟨(mem_filter.mp h).2,hS A (mem_filter.mp h).1⟩)
  · refine (short_ap_through_anchors (k := 24) huv (S := R) ?_).trans (by decide)
    intro A ha
    obtain ⟨ha,hl⟩ := mem_filter.mp ha
    obtain ⟨h₁,h₂⟩ := hp A (hSF ha) (not_le.mp hl)
    exact ⟨h₁,h₂,hS A ha,not_le.mp hl⟩

#print axioms stock24
#print axioms common24
end Erdos272.Nonstarred.Cutoff820.AllOrders
