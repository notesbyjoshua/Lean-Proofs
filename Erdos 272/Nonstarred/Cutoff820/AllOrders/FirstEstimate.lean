import Nonstarred.Cutoff820.AllOrders.MiddleStock
import Nonstarred.Cutoff820.AllOrders.StockSeries

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset Primitive
open scoped Classical

variable {n c Z s d : ℕ} {F S : Finset (Finset ℕ)} {W : Finset ℕ} {odd : Bool}

/-- Where a noncentral residue is possible it replaces the entire rooted
rectangle. Its quadratic contribution has already been budgeted. -/
noncomputable def extraArea (n c Z s d : ℕ) (odd : Bool) : ℝ :=
  if d = 1 ∨ (d = 2 ∧ odd = false) then rightArea n c Z s d
  else max (rightArea n c Z s d) (freeArea n s d - (pivotProduct n c Z:ℝ)/(d:ℝ)^2)

noncomputable def jointArea (n c Z s : ℕ) (odd : Bool) :=
  ∑ d ∈ Icc 1 ((n-1)/(s-1)), extraArea n c Z s d odd

private theorem step_span (hF : Admissible n F) {A : Finset ℕ} (ha : A ∈ F)
    (hs : s ≤ A.card) (h : APWithStep A d) : (s-1)*d ≤ n-1 := by
  obtain ⟨a,k,hk,h⟩ := h
  have he : A = (range k).image (fun i => a+i*d) := by
    ext t
    simp only [h,mem_image,mem_range]
    exact exists_congr fun _ => and_congr_right fun _ => eq_comm
  have hl : s ≤ k := hs.trans (by rw [he]; exact card_image_le.trans_eq (card_range k))
  have hx := (hF.1.1.1 _ ha _ ((h _).mpr ⟨0,hk,rfl⟩)).1
  have hy := (hF.1.1.1 _ ha _ ((h _).mpr ⟨k-1,by omega,rfl⟩)).2
  have := Nat.mul_le_mul_right d (Nat.sub_le_sub_right hl 1)
  omega

theorem joint_step (hn : 1 ≤ n) (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hp : Pivot F (c+Z)) (hz : c+Z ≤ n) (hs : 2 ≤ s)
    (hmin : ∀ A ∈ F, c ∉ A → s ≤ A.card)
    (hodd : (∃ T ∈ F, ∀ x ∈ T, ¬ 2 ∣ gapSize c x) → odd = true)
    (hd : 0 < d) (hSF : S ⊆ F) (hS : ∀ A ∈ S, APWithStep A d) :
    (S.card:ℝ) ≤ rootAllowance n c Z d +
      (if d ≤ (n-1)/(s-1) then extraArea n c Z s d odd else 0) := by
  have piv (A) (ha : A ∈ S) : ∃ y ∈ A, c+Z ≤ y := by
    obtain ⟨_,_,y,hy,_,hy'⟩ := hp _ (hSF ha)
    exact ⟨y,hy,hy'⟩
  split
  case isFalse h =>
    rw [add_zero]
    refine rooted_real hd hc hF hSF (fun A ha => ⟨?_,hS A ha⟩) piv
    by_contra he
    have := step_span hF (hSF ha) (hmin A (hSF ha) he) (hS A ha)
    apply h
    rw [Nat.le_div_iff_mul_le (by omega : 0 < s-1),Nat.mul_comm]
    exact this
  let P := S.filter (fun A => c ∈ A)
  let Q := S.filter (fun A => c ∉ A)
  have rooted : (P.card:ℝ) ≤ rootAllowance n c Z d :=
    rooted_real hd hc hF ((filter_subset _ _).trans hSF) (fun A ha =>
      ⟨(mem_filter.mp ha).2,hS A (mem_filter.mp ha).1⟩)
      (fun A ha => piv A (mem_filter.mp ha).1)
  by_cases halign : ∀ A ∈ S, ∀ x ∈ A, x%d = c%d
  · have hq : (Q.card:ℝ) ≤ rightArea n c Z s d := by
      refine real_aligned_stock (by omega) hd hF ((filter_subset _ _).trans hSF)
        ?_ (fun A ha => hp _ (hSF (mem_filter.mp ha).1)) hz
      intro A ha
      obtain ⟨ha,ho⟩ := mem_filter.mp ha
      exact ⟨ho,hmin A (hSF ha) ho,hS A ha,halign A ha⟩
    have eq : P.card + Q.card = S.card := filter_card_add_filter_neg_card_eq_card _
    rw [← eq,Nat.cast_add]
    refine add_le_add rooted (hq.trans ?_)
    unfold extraArea
    split
    · exact le_rfl
    · exact le_max_left _ _
  · have hr : ∀ A ∈ S, c ∉ A := by
      intro A ha hc'
      exact halign (fun B hb => center_residue hF (hSF hb) (hS B hb)
        (Or.inl ⟨A,hSF ha,hc',hS A ha⟩))
    have hfree : (S.card:ℝ) ≤ freeArea n s d := real_balanced_stock hn (by omega) hd hF hSF
      (fun A ha => ⟨hmin A (hSF ha) (hr A ha),hS A ha⟩)
    have hnot : ¬ (d = 1 ∨ d = 2 ∧ odd = false) := by
      rintro (rfl|⟨rfl,he⟩)
      · exact halign (fun _ _ x _ => by omega)
      · exact halign (fun B hb => center_residue hF (hSF hb) (hS B hb)
          (Or.inr ⟨rfl,fun h => by have := hodd h; simp [he] at this⟩))
    rw [extraArea,if_neg hnot]
    refine le_trans ?_ (add_le_add le_rfl (le_max_right _ _))
    unfold rootAllowance
    linarith only [hfree,show (0:ℝ) ≤ (↑(n-1 : ℕ):ℝ)/d by positivity]

theorem joint_sum (hn : 820 ≤ n) (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hp : Pivot F (c+Z)) (hz : c+Z ≤ n) (hs : 3 ≤ s)
    (hmin : ∀ A ∈ F, c ∉ A → s ≤ A.card)
    (hodd : (∃ T ∈ F, ∀ x ∈ T, ¬ 2 ∣ gapSize c x) → odd = true)
    (hSF : S ⊆ F) (hS : ∀ A ∈ S, 3 ≤ A.card ∧ NonemptyAP A) :
    (S.card:ℝ) ≤ 329/200*(pivotProduct n c Z:ℝ) + ↑(n-1 : ℕ) +
      8/819*(↑(n-1 : ℕ):ℝ)^2 + jointArea n c Z s odd := by
  let D := Icc 1 ((n-1)/2)
  let G := fun d => S.filter (fun A => APWithStep A d)
  have sub : S ⊆ D.biUnion G := by
    intro A ha
    obtain ⟨hl,a,d,k,hd,hk,h⟩ := hS A ha
    have e : APWithStep A d := ⟨a,k,hk,h⟩
    have hu := step_span hF (hSF ha) hl e
    exact mem_biUnion.mpr ⟨d,mem_Icc.mpr ⟨hd,by omega⟩,mem_filter.mpr ⟨ha,e⟩⟩
  have h : (S.card:ℝ) ≤ ∑ d ∈ D, ((G d).card:ℝ) := by
    exact_mod_cast ((card_le_card sub).trans card_biUnion_le)
  have hsum := sum_le_sum (s := D) (fun d hd => joint_step (by omega) hF hc hp hz
    (by omega : 2 ≤ s) hmin hodd (mem_Icc.mp hd).1 (S := G d)
    ((filter_subset _ _).trans hSF) (fun _ h => (mem_filter.mp h).2))
  have he : D.filter (fun d => d ≤ (n-1)/(s-1)) = Icc 1 ((n-1)/(s-1)) := by
    have hle : (n-1)/(s-1) ≤ (n-1)/2 :=
      (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
        ((Nat.mul_le_mul_left _ (by omega : 2 ≤ s-1)).trans (Nat.div_mul_le_self _ _))
    ext d
    simp only [D,mem_filter,mem_Icc]
    omega
  rw [sum_add_distrib,← sum_filter,he] at hsum
  exact (h.trans hsum).trans (add_le_add (root_series hn c Z) le_rfl)

theorem first_estimate (hn : 820 ≤ n) (hF : Admissible n F)
    (hp : Pivot F (c+Z)) (hz : c+Z ≤ n) (hc : c ∈ shortCore n F 3)
    (hd : n-1 < (shortRows F).card) (hw : W ∈ F) (ho : c ∉ W)
    (hmin : ∀ A ∈ F, c ∉ A → W.card ≤ A.card)
    (hodd : (∃ T ∈ F, ∀ x ∈ T, ¬ 2 ∣ gapSize c x) → odd = true) :
    let N := n-1
    (F.card:ℝ) ≤ 329/200*(pivotProduct n c Z:ℝ) + N + 8/819*(N:ℝ)^2 +
      jointArea n c Z W.card odd + ((W.card:ℝ)*N - (W.card:ℝ)^2/2) + 3*N := by
  intro N
  have hs : 3 ≤ W.card := by
    by_contra h
    exact ho ((mem_shortCore.mp hc).2 W hw (by omega))
  let P := F.filter (fun A => A.card = 2)
  let T := F.filter (fun A => A.card = 3)
  let X := rootedMembers (crookedMembers F) c
  let Y := crookedOff F c
  let G := F.filter (fun A => 3 ≤ A.card ∧ NonemptyAP A)
  obtain ⟨hc,hroot⟩ := mem_shortCore.mp hc
  have hst : shortRows F ⊆ P ∪ T := by
    intro A ha
    obtain ⟨ha,h⟩ := mem_filter.mp ha
    have := row_min hF A ha
    simp only [P,T,mem_union,mem_filter,ha,true_and]
    omega
  have hpt := lt_of_lt_of_le hd ((card_le_card hst).trans (card_union_le P T))
  have hy : P.card + Y.card ≤ 3*n-5 := by
    refine many_short_sharp (by omega) hc hF hpt ?_ ?_ (filter_subset _ _)
      (fun _ h => (mem_filter.mp h).2)
    · intro A ha
      obtain ⟨ha,h⟩ := mem_filter.mp ha
      exact ⟨ha,hroot A ha (by omega),h⟩
    · intro A ha
      obtain ⟨ha,h⟩ := mem_filter.mp ha
      exact ⟨ha,hroot A ha h.le,h⟩
  have hsub : F ⊆ G ∪ X ∪ (P ∪ Y) := by
    intro A ha
    have hlo := row_min hF A ha
    by_cases ht : A.card = 2
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨ha,ht⟩))
    by_cases hap : NonemptyAP A
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ha,by omega,hap⟩))
    have hk : A ∈ crookedMembers F := mem_filter.mpr ⟨ha,hap⟩
    by_cases he : c ∈ A
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hk,he⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hk,he⟩))
  have hle := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le G X) (card_union_le P Y)))
  have hG := joint_sum hn hF hc hp hz hs hmin hodd (S := G)
    (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
  have ht : X.card + W.card.choose 2 ≤ W.card*(n-2) := rooted_contact hF hc hw ho
  have hc2 (m : ℕ) : 2*m.choose 2+m=m^2 := by
    induction m with
    | zero => decide
    | succ m ih =>
      rw [Nat.choose_succ_succ' m 1,Nat.choose_one_right,show (1:ℕ)+1 = 2 from rfl]
      nlinarith
  have hxn : 2*X.card + W.card^2 ≤ 2*W.card*N := by
    have he : n-2+1=N := by unfold N; omega
    have hh := congrArg (fun k => W.card*k) he
    dsimp only at hh
    nlinarith only [ht,hc2 W.card,hh,Nat.zero_le W.card]
  have hX : 2*(X.card:ℝ)+(W.card:ℝ)^2 ≤ 2*W.card*(N:ℝ) := by exact_mod_cast hxn
  have htot : (F.card:ℝ) ≤ (G.card:ℝ) + X.card + 3*N := by
    exact_mod_cast (show F.card ≤ G.card + X.card + 3*N by unfold N; omega)
  unfold N at *
  linarith only [hG,hX,htot]

#print axioms joint_step
#print axioms joint_sum
#print axioms first_estimate
end Erdos272.Nonstarred.Cutoff820.AllOrders
