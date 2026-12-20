import Nonstarred.Cutoff820.AllOrders.HighOmitter
import Nonstarred.Cutoff820.AllOrders.DenseChecks
import Nonstarred.Cutoff820.AllOrders.DenseBranch
import Nonstarred.NearStarLean.LineWindows

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset DenseChecks
open scoped Classical

theorem sum_shift (f : ℕ → ℕ) (a k : ℕ) :
    addUp (fun i => f (a+i)) k = ∑ i ∈ Icc (a+1) (a+k), f i := by
  induction k with
  | zero => simp [addUp]
  | succ k ih =>
    change addUp (fun i => f (a+i)) k + f (a+(k+1)) = _
    rw [ih,show Icc (a+1) (a+(k+1)) = insert (a+(k+1)) (Icc (a+1) (a+k)) by
      ext; simp only [mem_Icc,mem_insert]; omega,
      sum_insert (by simp only [mem_Icc]; omega),add_comm]

theorem residual_numeric {n s X : ℕ} (hn : 820 ≤ n) (hu : n < 1350)
    (hs : 200*s ≤ 17*(n-1)) (hl : 2*n < 25*s)
    (hx : X + s.choose 2 ≤ s*(n-2)) :
    genuineStock n + X + (3*n-5) ≤ n.choose 2 + 1 + (if n = 841 then 42 else 0) := by
  have h := all_test n hn hu
  let m := 17*(n-1)/200
  have hsm : s ≤ m := by unfold m; omega
  have hm : m ≤ n-2 := by unfold m; omega
  have h₁ : addUp (cap n) ((n-1)/2) = genuineStock n := by
    simpa only [Nat.zero_add,genuineStock,cap] using sum_shift (cap n) 0 ((n-1)/2)
  unfold test at h
  dsimp only at h
  rw [h₁] at h
  change genuineStock n + m*(n-2) + (3*n-5) ≤
    n*(n-1)/2 + 1 + m*(m-1)/2 + (if n = 841 then 42 else 0) at h
  rw [Nat.choose_two_right] at hx ⊢
  have h₂ : 2*(s*(n-2)) + m*(m-1) ≤ 2*(m*(n-2)) + s*(s-1) := by
    have e₁ : m-1+1 = m := by omega
    have e₂ : s-1+1 = s := by omega
    have h₃ := Nat.mul_le_mul_left (m-s) (show m+s ≤ 2*(n-2) by omega)
    have e₄ : m-s+s = m := by omega
    nlinarith only [h₃,congrArg (fun t => m*t) e₁,congrArg (fun t => s*t) e₂,
      congrArg (fun t => (m+s)*t) e₄,congrArg (fun t => (n-2)*t) e₄]
  omega

theorem root_cap841 {c d : ℕ} {F T : Finset (Finset ℕ)}
    (hF : Admissible 841 F) (hT : T ⊆ F) (hd : 13 ≤ d)
    (hc : c ∈ shortCore 841 F 65) (hstep : ∀ A ∈ T, 3 ≤ A.card ∧ APWithStep A d) :
    T.card ≤ ((c-1)/d+1)*((841-c)/d+1) := by
  let S := range ((c-1)/d+1) ×ˢ range ((841-c)/d+1)
  have sub : T ⊆ S.image (scaledRootedInterval c d) := by
    intro A ha
    obtain ⟨_,a,k,hk,h⟩ := hstep A ha
    have he : A = (range k).image (fun j => a+j*d) := by
      ext t
      simp only [h,mem_image,mem_range]
      exact exists_congr fun _ => and_congr_right fun _ => eq_comm
    have hcard : A.card ≤ k := by rw [he]; exact card_image_le.trans_eq (card_range _)
    have hx := (hF.1.1.1 A (hT ha) _ ((h _).mpr ⟨0,hk,rfl⟩)).1
    have hy := (hF.1.1.1 A (hT ha) _ ((h _).mpr ⟨k-1,by omega,rfl⟩)).2
    have := Nat.mul_le_mul_left (k-1) hd
    have hroot := (mem_shortCore.mp hc).2 A (hT ha) (by omega)
    obtain ⟨i,hi,hi'⟩ := (h c).mp hroot
    have h₁ : i ≤ (c-1)/d := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by omega)
    have h₂ : k-1-i ≤ (841-c)/d := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < d),Nat.sub_mul]
      have := Nat.mul_le_mul_right d (by omega : i ≤ k-1)
      omega
    refine mem_image.mpr ⟨(i,k-1-i),mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le h₁),mem_range.mpr (Nat.lt_succ_of_le h₂)⟩,?_⟩
    have hk' : i+(k-1-i)+1 = k := by omega
    have ha' : c-i*d = a := by omega
    simp [he,scaledRootedInterval,hk',ha']
  have h := (card_le_card sub).trans card_image_le
  simpa only [S,card_product,card_range] using h

theorem stock841 {c : ℕ} {F G : Finset (Finset ℕ)} (hF : Admissible 841 F)
    (hc : c ∈ shortCore 841 F 65) (hg : G ⊆ F)
    (hs : ∀ A ∈ G, 3 ≤ A.card ∧ NonemptyAP A) :
    G.card + 42 ≤ genuineStock 841 := by
  have h := saved c (mem_Icc.mp (mem_shortCore.mp hc).1).2
  rw [sum_shift] at h
  let gain := fun d => if 13 ≤ d then save c d else 0
  have hsum : 42 ≤ ∑ d ∈ Icc 1 ((841-1)/2), gain d := by
    refine h.trans ?_
    calc
      _ = ∑ d ∈ Icc (12+1) (12+13), gain d := by
        refine sum_congr rfl fun d hd => ?_
        exact (if_pos (show 13 ≤ d from (mem_Icc.mp hd).1)).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun d hd => by
        obtain ⟨_,_⟩ := mem_Icc.mp hd; exact mem_Icc.mpr (by omega)) (fun _ _ _ => Nat.zero_le _)
  refine (Nat.add_le_add_left hsum _).trans
    (genuine_ap_stock_bound_with_savings hF hg hs ?_)
  intro d hd T ht hstep
  have h₁ := fixed_step_genuine_stock hF (ht.trans hg) (mem_Icc.mp hd).1 hstep
  unfold gain
  split
  · next hd' =>
    have h₂ := root_cap841 hF (ht.trans hg) hd' hc hstep
    unfold save cap
    omega
  · simpa using h₁

#print axioms residual_numeric
#print axioms stock841

theorem dense_residual (n c : ℕ) {F : Finset (Finset ℕ)} {B : Finset ℕ}
    (hn : 820 ≤ n) (hF : Admissible n F) (hc : c ∈ shortCore n F 3)
    (hd : n-1 < (shortRows F).card)
    (hb : B ∈ F) (hom : c ∉ B)
    (hc65 : c ∈ shortCore n F 65)
    (hu : n < 1350) (hl : 2*n < 25*B.card) (hs : 200*B.card ≤ 17*(n-1)) :
    F.card ≤ n.choose 2+1 := by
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
  have hstock : G.card + (if n = 841 then 42 else 0) ≤ genuineStock n := by
    split
    · next he =>
      subst n
      exact stock841 hF hc65 (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
    · exact genuine_ap_stock_bound hF (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
  have hsum := residual_numeric hn hu hs hl (rooted_contact hF hc hb hom)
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
  unfold X at hle
  omega

theorem remaining_low {n s c : ℕ} {F : Finset (Finset ℕ)} {B : Finset ℕ}
    (hn : 820 ≤ n) (hF : Admissible n F) (hbig : n.choose 2+1 < F.card)
    (hc : c ∈ shortCore n F (s-1)) (hd : n-1 < (shortRows F).card)
    (hb : B ∈ F) (hom : c ∉ B) (hsize : B.card = s) (hs : 6 < s) :
    17*(n-1) < 200*s := by
  have hc₃ := shortCore_antitone (by omega : 3 ≤ s-1) hc
  have hh := mt (dense_small n c hn hF hc₃ hd hb hom) (not_le_of_gt hbig)
  by_contra! ht
  have hc₆₅ := shortCore_antitone (by omega : 65 ≤ s-1) hc
  exact (not_le_of_gt hbig) (dense_residual n c hn hF hc₃ hd hb hom hc₆₅
    (by omega) (by omega) (by omega))

#print axioms remaining_low

/-- Every counterexample with many short rows has a single pair of thresholds
and center in the intermediate range. No square-root cutoff is required. -/
theorem dense_window {n : ℕ} {F : Finset (Finset ℕ)}
    (hn : 820 ≤ n) (hF : Admissible n F) (hbig : n.choose 2 + 1 < F.card)
    (hd : n-1 < (shortRows F).card) :
    ∃ r s c, 2 ≤ r ∧ r ≤ s ∧ 6 < s ∧ s+(3*n+2)/10 < n ∧
      (shortCore n F r).card ≤ 1 ∧ (∀ j < r, 1 < (shortCore n F j).card) ∧
      shortCore n F s = ∅ ∧ c ∈ shortCore n F (s-1) ∧
      (∃ B ∈ F, c ∉ B ∧ B.card = s) ∧
      PriceTests n r (n-2) F ∧ PriceTests n s (contactBudget n s) F ∧
      17*(n-1) < 200*s ∧ 1000*s ≤ 502*(n-1) := by
  obtain ⟨r,s,c,h₂,hrs,hs,hu,hr,hfirst,he,hc,⟨B,hb,hom,hsize⟩,hp,hq,_⟩ :=
    rank_witnesses hn hF hbig
  exact ⟨r,s,c,h₂,hrs,hs,hu,hr,hfirst,he,hc,⟨B,hb,hom,hsize⟩,hp,hq,
    remaining_low hn hF hbig hc hd hb hom hsize hs,
    remaining_dense hn hF hbig hc hd hu hb hom hsize⟩

#print axioms dense_window
end Erdos272.Nonstarred.Cutoff820.AllOrders
