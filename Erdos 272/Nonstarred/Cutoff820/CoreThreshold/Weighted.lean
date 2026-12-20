import Nonstarred.Cutoff820.CrossContactGeometry.IntervalStock
import Nonstarred.Cutoff820.DivisorBudget.Core
import Nonstarred.Cutoff820.CoreThreshold.Floor

namespace Erdos272.Nonstarred.Cutoff820

open Finset

/-- A missing center forces a contact in each chosen omitter. The
second contact cannot be the first site or the missing center. -/
theorem outside_pairs_at_cost {cost n : ℕ} {Z : Finset ℕ} {F Y : Finset (Finset ℕ)}
    {W : Finset ℕ} (hF : Admissible n F)
    (hcost : ∀ {x y : ℕ} {S : Finset (Finset ℕ)}, S ⊆ crookedMembers F →
      x ≠ y → (∀ A ∈ S, x ∈ A ∧ y ∈ A) → 6*S.card ≤ cost)
    (hmeet : ∀ A ∈ Y, (A ∩ W).Nonempty)
    (D : ℕ → Finset ℕ) (hD : ∀ x ∈ W \ Z, D x ∈ F ∧ x ∉ D x)
    (hY : Y ⊆ crookedMembers F) (havoid : ∀ A ∈ Y, ∀ z ∈ A, z ∉ Z) :
    6*Y.card ≤ (∑ x ∈ W \ Z, (D x \ Z).card)*cost := by
  classical
  have hYF : Y ⊆ F := hY.trans (filter_subset _ _)
  have charge (T : Finset (Finset ℕ)) (hT : T ⊆ Y) (U : Finset ℕ)
      (hu : ∀ A ∈ T, (A ∩ U).Nonempty) :
      6*T.card ≤ ∑ x ∈ U \ Z, 6*(rootedMembers T x).card := by
    have hsub : T ⊆ (U \ Z).biUnion (rootedMembers T) := by
      intro A hA
      obtain ⟨x,hx⟩ := hu A hA
      obtain ⟨hxA,hxU⟩ := mem_inter.mp hx
      exact mem_biUnion.mpr ⟨x,mem_sdiff.mpr
        ⟨hxU,havoid A (hT hA) x hxA⟩,mem_filter.mpr ⟨hA,hxA⟩⟩
    rw [← mul_sum]
    exact Nat.mul_le_mul_left 6 ((card_le_card hsub).trans card_biUnion_le)
  refine (charge Y (Subset.refl _) W hmeet).trans ?_
  rw [sum_mul]
  apply sum_le_sum
  intro x hx
  have hX : rootedMembers Y x ⊆ Y := filter_subset _ _
  refine (charge _ hX (D x) (fun _ h => admissible_members_meet hF (hYF (hX h))
    (hD x hx).1)).trans ?_
  rw [show (D x \ Z).card*cost = ∑ _ ∈ D x \ Z, cost by simp]
  apply sum_le_sum
  intro y hy
  apply hcost (x := x) (y := y)
    ((filter_subset _ _).trans (hX.trans hY))
    (fun he => (hD x hx).2 (he.symm ▸ (mem_sdiff.mp hy).1))
  intro A hA
  exact ⟨(mem_filter.mp (mem_filter.mp hA).1).2,(mem_filter.mp hA).2⟩

theorem weighted_outside_pairs {n : ℕ} {Z : Finset ℕ} {F Y : Finset (Finset ℕ)}
    {W : Finset ℕ} (hn : 820 ≤ n) (hF : Admissible n F)
    (hmeet : ∀ A ∈ Y, (A ∩ W).Nonempty)
    (D : ℕ → Finset ℕ) (hD : ∀ x ∈ W \ Z, D x ∈ F ∧ x ∉ D x)
    (hY : Y ⊆ crookedMembers F) (havoid : ∀ A ∈ Y, ∀ z ∈ A, z ∉ Z) :
    6*Y.card ≤ (∑ x ∈ W \ Z, (D x \ Z).card)*(11*n) := by
  exact outside_pairs_at_cost hF (fun h => crooked_fixed_pair_scaled hn hF h)
    hmeet D hD hY havoid

theorem leaf_pairs_at_cost {cost n c : ℕ} {F Y : Finset (Finset ℕ)}
    {W : Finset ℕ} (hF : Admissible n F)
    (hcost : ∀ {x y : ℕ} {S : Finset (Finset ℕ)}, S ⊆ crookedMembers F →
      x ≠ y → (∀ A ∈ S, x ∈ A ∧ y ∈ A) → 6*S.card ≤ cost)
    (hmeet : ∀ A ∈ Y, (A ∩ W).Nonempty)
    (D : ℕ → Finset ℕ) (hD : ∀ x ∈ W.erase c, D x ∈ F ∧ x ∉ D x)
    (hY : Y ⊆ crookedMembers F) (havoid : ∀ A ∈ Y, c ∉ A) :
    6*Y.card ≤ (∑ x ∈ W.erase c, ((D x).erase c).card)*cost := by
  have hm : ∀ U : Finset ℕ, U \ {c} = U.erase c := by
    intro U
    ext x
    simp [and_comm]
  have ht := outside_pairs_at_cost (Z := {c}) hF hcost hmeet D
    (by rw [hm]; exact hD) hY (by
      intro A hA z hz h
      exact havoid A hA ((mem_singleton.mp h) ▸ hz))
  simp only [hm] at ht
  exact ht

theorem weighted_leaf_pairs {n c : ℕ} {F Y : Finset (Finset ℕ)}
    {W : Finset ℕ} (hn : 820 ≤ n) (hF : Admissible n F)
    (hmeet : ∀ A ∈ Y, (A ∩ W).Nonempty)
    (D : ℕ → Finset ℕ) (hD : ∀ x ∈ W.erase c, D x ∈ F ∧ x ∉ D x)
    (hY : Y ⊆ crookedMembers F) (havoid : ∀ A ∈ Y, c ∉ A) :
    6*Y.card ≤ (∑ x ∈ W.erase c, ((D x).erase c).card)*(11*n) := by
  exact leaf_pairs_at_cost hF (fun h => crooked_fixed_pair_scaled hn hF h)
    hmeet D hD hY havoid

private theorem twice_core_choose (a : ℕ) :
    2 * (a.choose 2 : ℝ) = (a : ℝ) * (a - 1) := by
  cases a with
  | zero => simp
  | succ a =>
      have h := Nat.succ_mul_choose_eq a 1
      rw [Nat.choose_one_right] at h
      have h' := congrArg (fun x : ℕ => (x : ℝ)) h
      push_cast at h'
      simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
      simp only [Nat.succ_eq_add_one] at h'
      nlinarith only [h']

/-- Six times the available linear coefficient, scaled by 1000.
The finite range uses the sieved prime catalogue. -/
def coreAllowance (n : ℕ) : ℕ :=
  if n < 1350 then max 327500 (501*n-102720) else 433*n-27600

theorem weighted_count_at_cost {n c cost loss : ℕ} {F : Finset (Finset ℕ)} {B : Finset ℕ}
    (hn : 820 ≤ n) (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hpair : ∀ A ∈ F, A.card = 2 → c ∈ A)
    (hBF : B ∈ F) (hcB : c ∉ B) (hb : 10*B.card ≤ n)
    (havoid : ∀ Y ⊆ crookedMembers F, (∀ A ∈ Y, c ∉ A) → 6*Y.card ≤ cost)
    (hstock : ∀ P ⊆ F, (∀ A ∈ P, 3 ≤ A.card ∧ NonemptyAP A) →
      P.card+loss ≤ genuineStock n)
    (hbudget : 5670*B.card*n+1000*cost ≤ coreAllowance n*n+6000*loss) :
    F.card ≤ n.choose 2+1 := by
  classical
  let K := crookedMembers F
  let X := rootedMembers K c
  let Y := K \ X
  let P := (F \ K).filter (fun A => 3 ≤ A.card)
  let J := (F \ K).filter (fun A => ¬ 3 ≤ A.card)
  have hKF : K ⊆ F := filter_subset _ _
  have hXK : X ⊆ K := filter_subset _ _
  have hYK : Y ⊆ K := sdiff_subset
  have hxN := rooted_exact_slots hF hc (S := X)
    (fun _ h => h) hBF hcB (fun _ h => admissible_members_meet hF (hKF (hXK h)) hBF)
  have hyN := havoid Y hYK
    (fun A hA h => (mem_sdiff.mp hA).2 (mem_filter.mpr ⟨hYK hA,h⟩))
  have hP := hstock P ((filter_subset _ _).trans sdiff_subset)
    (fun A hA => ⟨(mem_filter.mp hA).2,Classical.byContradiction (fun he =>
      (mem_sdiff.mp (mem_filter.mp hA).1).2
        (mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hA).1).1,he⟩))⟩)
  have hJF : J ⊆ F := (filter_subset _ _).trans sdiff_subset
  have hJ := rooted_pairs_paid_by_omitter hF hJF hBF hcB (by
    intro A hA
    have h := rooted_card_ge_two hF (hJF hA)
    have hcontra := (mem_filter.mp hA).2
    have he : A.card = 2 := by omega
    exact ⟨hpair A (hJF hA) he,he⟩)
  have hsplit₁ : P.card+J.card = (F \ K).card := filter_card_add_filter_neg_card_eq_card _
  have hsplit₂ : (F \ K).card+K.card=F.card := card_sdiff_add_card_eq_card hKF
  have hsplit₃ : Y.card+X.card=K.card := card_sdiff_add_card_eq_card hXK
  have hsum : (F.card : ℝ)+loss ≤ genuineStock n+(B.card : ℝ)+Y.card+X.card := by
    exact_mod_cast (show F.card+loss ≤ genuineStock n+B.card+Y.card+X.card by omega)
  have hx' : (X.card : ℝ)+((n-1-B.card).choose 2 : ℕ) ≤
      ((n-1).choose 2 : ℕ)+(↑(exceptionSlots n c n).card : ℝ) := by exact_mod_cast hxN
  have hleft := twice_core_choose (n-1-B.card)
  have hright := twice_core_choose (n-1)
  rw [Nat.cast_sub (by omega : B.card ≤ n-1),Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at hleft
  rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at hright
  have hx : (X.card : ℝ)+B.card ≤ (189/200)*(B.card : ℝ)*n+
      (121/80000)*(n : ℝ)^2+(exceptionSlots n c n).card := by
    linarith only [hx',hleft,hright,sq_nonneg ((B.card : ℝ)-11/200*n),
      show (0 : ℝ) ≤ B.card by positivity]
  have hy : 6*(Y.card : ℝ) ≤ cost := by exact_mod_cast hyN
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hlog := mul_le_mul_of_nonneg_right (log_half_at_820 hn) hn0
  have hg := sharp_stock_bound hn
  have hbud : 5670*(B.card : ℝ)*n+1000*cost ≤ (coreAllowance n : ℝ)*n+6000*loss := by
    exact_mod_cast hbudget
  have hR : 2*(F.card : ℝ) ≤ (n : ℝ)*((n : ℝ)-1)+2 := by
    unfold coreAllowance at hbud
    by_cases h : n < 1350
    · rw [if_pos h] at hbud
      have he : ((exceptionSlots n c n).card : ℝ) ≤ reducedExceptionBound n := by
        exact_mod_cast (exception_slots_floor_bound hc).trans (floor_exception_le_reduced (by omega))
      by_cases hm : 501*n-102720 ≤ 327500
      · rw [max_eq_left hm] at hbud
        push_cast at hbud
        have hex : 240000*((genuineStock n : ℝ)+reducedExceptionBound n)+
            363*(n : ℝ)*n+40*327500*(n : ℝ) ≤ 240000*((n.choose 2 : ℝ)+1) := by
          exact_mod_cast stock_floor hn (by omega)
        linarith only [hsum,hx,hy,hbud,he,hex,twice_core_choose n]
      · rw [max_eq_right (by omega : 327500 ≤ 501*n-102720),
            Nat.cast_sub (by omega : 102720 ≤ 501*n)] at hbud
        push_cast at hbud
        have hr := half_exception_bound hn
        linarith only [hsum,hx,hy,hlog,hg,hbud,he,hr,sq_nonneg (n : ℝ)]
    · rw [if_neg h,Nat.cast_sub (by omega : 27600 ≤ 433*n)] at hbud
      push_cast at hbud
      have he := exception_slots_at_1350 (by omega) hc
      linarith only [hsum,hx,hy,hlog,hg,hbud,he,sq_nonneg (n : ℝ)]
  rw [← Nat.cast_one (R := ℝ),← Nat.cast_sub (show 1 ≤ n by omega)] at hR
  have hNat : 2*F.card ≤ n*(n-1)+2 := by exact_mod_cast hR
  rw [Nat.choose_two_right]
  omega

theorem weighted_core_count {n c q loss : ℕ} {F : Finset (Finset ℕ)} {B : Finset ℕ}
    (hn : 820 ≤ n) (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hpair : ∀ A ∈ F, A.card = 2 → c ∈ A)
    (hBF : B ∈ F) (hcB : c ∉ B) (hb : 10*B.card ≤ n)
    (havoid : ∀ Y ⊆ crookedMembers F, (∀ A ∈ Y, c ∉ A) → 6*Y.card ≤ q*(11*n))
    (hstock : ∀ P ⊆ F, (∀ A ∈ P, 3 ≤ A.card ∧ NonemptyAP A) →
      P.card+loss ≤ genuineStock n)
    (hbudget : (5670*B.card+11000*q)*n ≤ coreAllowance n*n+6000*loss) :
    F.card ≤ n.choose 2+1 := by
  refine weighted_count_at_cost hn hF hc hpair hBF hcB hb havoid hstock ?_
  linarith only [hbudget]

#print axioms weighted_count_at_cost

private theorem core_leaf_bound {n k c : ℕ} {F : Finset (Finset ℕ)} {W : Finset ℕ}
    (hn : 820 ≤ n) (hF : Admissible n F)
    (hcore : shortCore n F k = {c}) (hw : W ∈ F) (hsize : W.card ≤ k) :
    ∀ Y ⊆ crookedMembers F, (∀ A ∈ Y, c ∉ A) →
      6*Y.card ≤ ((W.card-1)*(k-1))*(11*n) := by
  classical
  have hc := mem_shortCore.mp (show c ∈ shortCore n F k by simp [hcore])
  have hcW := hc.2 W hw hsize
  have data x : ∃ D : Finset ℕ, x ∈ W.erase c →
      D ∈ F ∧ x ∉ D ∧ (D.erase c).card ≤ k-1 := by
    by_cases hx : x ∈ W.erase c
    · obtain ⟨hne,hxW⟩ := mem_erase.mp hx
      obtain ⟨D,hD,hxD,hsD⟩ := shortCore_contact (F := F) (k := k)
        (mem_Icc.mpr (hF.1.1.1 W hw x hxW)) (by simp [hcore,hne])
      refine ⟨D,fun _ => ⟨hD,hxD,?_⟩⟩
      rw [card_erase_of_mem (hc.2 D hD hsD)]
      omega
    · exact ⟨∅,fun h => (hx h).elim⟩
  choose D hD using data
  intro Y hY ha
  have hYF : Y ⊆ F := hY.trans (filter_subset _ _)
  have ht := weighted_leaf_pairs (c := c) (Y := Y) (W := W) hn hF
    (fun A hA => admissible_members_meet hF (hYF hA) hw) D
    (fun x hx => ⟨(hD x hx).1,(hD x hx).2.1⟩) hY ha
  have hq := sum_le_sum (s := W.erase c) (fun x hx => (hD x hx).2.2)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_erase_of_mem hcW] at hq
  exact ht.trans (Nat.mul_le_mul_right _ hq)

/-- Members through the last common site can use a witness at a
later level than the first short row. -/
theorem core_level_budget {n k c loss : ℕ} {F : Finset (Finset ℕ)} {W B : Finset ℕ}
    (hn : 820 ≤ n) (hF : Admissible n F) (hk : 2 ≤ k)
    (hcore : shortCore n F k = {c}) (hw : W ∈ F) (hsize : W.card ≤ k)
    (hB : B ∈ F) (hcB : c ∉ B) (hb : 10*B.card ≤ n)
    (hstock : ∀ P ⊆ F, (∀ A ∈ P, 3 ≤ A.card ∧ NonemptyAP A) →
      P.card+loss ≤ genuineStock n)
    (hbudget : (5670*B.card+11000*((W.card-1)*(k-1)))*n ≤ coreAllowance n*n+6000*loss) :
    F.card ≤ n.choose 2+1 := by
  classical
  have hc := mem_shortCore.mp (show c ∈ shortCore n F k by simp [hcore])
  refine weighted_core_count hn hF hc.1 (fun A hA hs => hc.2 A hA (by omega))
    hB hcB hb (core_leaf_bound hn hF hcore hw hsize) hstock hbudget

theorem core_level_no_loss {n k c : ℕ} {F : Finset (Finset ℕ)} {W B : Finset ℕ}
    (hn : 820 ≤ n) (hF : Admissible n F) (hk : 2 ≤ k)
    (hcore : shortCore n F k = {c}) (hw : W ∈ F) (hsize : W.card ≤ k)
    (hB : B ∈ F) (hcB : c ∉ B)
    (hbudget : (5670*B.card+11000*((W.card-1)*(k-1))) ≤ coreAllowance n) :
    F.card ≤ n.choose 2+1 := by
  have hb : 10*B.card ≤ n := by unfold coreAllowance at hbudget; split at hbudget <;> omega
  refine core_level_budget (loss := 0) hn hF hk hcore hw hsize hB hcB hb
    (fun P hPF hP => by simpa using genuine_ap_stock_bound hF hPF hP) ?_
  simpa using Nat.mul_le_mul_right n hbudget

theorem singleton_three_extended {n c : ℕ} {F : Finset (Finset ℕ)} {B : Finset ℕ}
    (hn : 820 ≤ n) (hF : Admissible n F) (hcore : shortCore n F 3 = {c})
    (hB : B ∈ F) (hcB : c ∉ B) (hb : 410*B.card ≤ 23*n ∨ (1350 ≤ n ∧ 15*B.card ≤ n)) :
    F.card ≤ n.choose 2+1 := by
  obtain ⟨W,hw,hs⟩ := exists_small_row_at_first_contact (n := n) (F := F)
    (r := 3) (by omega) (by simp [hcore])
  apply core_level_no_loss hn hF (by decide : 2 ≤ 3) hcore hw hs hB hcB
  unfold coreAllowance
  split <;> omega

/-- The size-three core may still have two or three sites. -/
theorem singleton_four_from_short_row {n c : ℕ} {F : Finset (Finset ℕ)} {W B : Finset ℕ}
    (hn : 820 ≤ n) (hF : Admissible n F) (hcore : shortCore n F 4 = {c})
    (hw : W ∈ F) (hs : W.card ≤ 3)
    (hB : B ∈ F) (hcB : c ∉ B) (hb : 400*B.card^2 ≤ 729*n) :
    F.card ≤ n.choose 2+1 := by
  have hlin : 21*B.card ≤ n := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    nlinarith only [hb,Nat.mul_le_mul_left n hn,Nat.zero_le n]
  apply core_level_no_loss hn hF (by decide : 2 ≤ 4) hcore hw (by omega) hB hcB
  unfold coreAllowance
  split <;> omega

theorem singleton_four_middle_hole {n c : ℕ} {F : Finset (Finset ℕ)} {W B D : Finset ℕ}
    (hn : 820 ≤ n) (hF : Admissible n F) (hcore : shortCore n F 4 = {c})
    (hw : W ∈ F) (hs : W.card ≤ 3)
    (hB : B ∈ F) (hcB : c ∉ B) (hb : 14*B.card ≤ n)
    (hd : D ∈ F) (hhole : ∀ x ∈ D, x ≤ n/3 ∨ n+1-n/3 ≤ x) :
    F.card ≤ n.choose 2+1 := by
  refine core_level_budget (loss := n^2/40) hn hF (by decide : 2 ≤ 4) hcore hw
    (by omega) hB hcB (by omega)
    (fun _ hPF hP => genuine_stock_saves_middle_third_hole hn hF hPF hP hd hhole) ?_
  have hl : (5670*B.card+11000*((W.card-1)*(4-1))) ≤ coreAllowance n+149*n := by
    unfold coreAllowance
    split <;> omega
  have hm := Nat.mul_le_mul_right n hl
  rw [Nat.add_mul (coreAllowance n) (149*n) n,Nat.mul_assoc 149 n n,← pow_two] at hm
  have hsq : 6000 ≤ n^2 := by nlinarith
  omega

/-- Only the rows missing every site of H need a contact outside H.
For them both contacts must be outside H. -/
theorem shared_core_count {n k c loss : ℕ} {F : Finset (Finset ℕ)}
    {W B H : Finset ℕ} (hn : 820 ≤ n) (hF : Admissible n F)
    (hk : 2 ≤ k) (hH : shortCore n F k = H) (hc : c ∈ H)
    (hw : W ∈ F) (hs : W.card ≤ k)
    (hB : B ∈ F) (hcB : c ∉ B) (hb : 10*B.card ≤ n)
    (D : ℕ → Finset ℕ) (hD : ∀ x ∈ H.erase c, D x ∈ F ∧ x ∉ D x)
    (hstock : ∀ P ⊆ F, (∀ A ∈ P, 3 ≤ A.card ∧ NonemptyAP A) →
      P.card+loss ≤ genuineStock n)
    (hbudget : (5670*B.card+11000*((∑ x ∈ H.erase c, ((D x).erase c).card)
      +(W.card-H.card)*(k-H.card)))*n ≤ coreAllowance n*n+6000*loss) :
    F.card ≤ n.choose 2+1 := by
  classical
  have hsub (A : Finset ℕ) (hA : A ∈ F) (ha : A.card ≤ k) : H ⊆ A :=
    fun x hx => (mem_shortCore.mp (show x ∈ shortCore n F k by rwa [hH])).2 A hA ha
  have hcg := (mem_shortCore.mp (show c ∈ shortCore n F k by rwa [hH])).1
  refine weighted_core_count hn hF hcg (fun A hA ha => hsub A hA (by omega) hc)
    hB hcB hb ?_ hstock hbudget
  intro Y hY ha
  let T := Y.filter (fun A => (A ∩ H).Nonempty)
  let R := Y \ T
  have hT : T ⊆ Y := filter_subset _ _
  have hR : R ⊆ Y := sdiff_subset
  have hRF := hR.trans (hY.trans (filter_subset _ _))
  have ht := weighted_leaf_pairs (Y := T) (W := H) (c := c) hn hF
    (fun _ h => (mem_filter.mp h).2) D hD (hT.trans hY) (fun A h => ha A (hT h))
  have data x : ∃ E : Finset ℕ, x ∈ W \ H →
      E ∈ F ∧ x ∉ E ∧ (E \ H).card ≤ k-H.card := by
    by_cases hx : x ∈ W \ H
    · obtain ⟨hxW,hxH⟩ := mem_sdiff.mp hx
      obtain ⟨E,hE,hxE,he⟩ := shortCore_contact (F := F) (k := k)
        (mem_Icc.mpr (hF.1.1.1 W hw x hxW)) (by rwa [hH])
      refine ⟨E,fun _ => ⟨hE,hxE,?_⟩⟩
      have := card_sdiff_add_card_eq_card (hsub E hE he)
      omega
    · exact ⟨∅,fun h => (hx h).elim⟩
  choose E hE using data
  have hr := weighted_outside_pairs (Y := R) (Z := H) (W := W) hn hF
    (fun _ h => admissible_members_meet hF (hRF h) hw) E
    (fun x hx => ⟨(hE x hx).1,(hE x hx).2.1⟩) (hR.trans hY) (by
      intro A hA z hz hzH
      exact (mem_sdiff.mp hA).2 (mem_filter.mpr ⟨hR hA,⟨z,mem_inter.mpr ⟨hz,hzH⟩⟩⟩))
  have hq := sum_le_sum (s := W \ H) (fun x hx => (hE x hx).2.2)
  have hcard : (W \ H).card = W.card-H.card := by
    have := card_sdiff_add_card_eq_card (hsub W hw hs)
    omega
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,hcard] at hq
  have heq : R.card+T.card = Y.card := card_sdiff_add_card_eq_card hT
  rw [← heq,Nat.mul_add,Nat.add_mul, Nat.add_comm (6*R.card)]
  exact Nat.add_le_add ht (hr.trans (Nat.mul_le_mul_right _ hq))

/-- If the later core is empty, the last omitter need not contain c.
In this case charge r instead of r-1 for each remaining shared site. -/
theorem two_level_exclusion {n k r c : ℕ} {F : Finset (Finset ℕ)}
    {W B H : Finset ℕ} (hn : 820 ≤ n) (hF : Admissible n F)
    (hk : 2 ≤ k) (hH : shortCore n F k = H) (hc : c ∈ H)
    (hw : W ∈ F) (hs : W.card ≤ k)
    (hB : B ∈ F) (hcB : c ∉ B) (hr : shortCore n F r ⊆ {c})
    (hbudget : (5670*B.card+11000*((H.card-1)*(if c ∈ shortCore n F r then r-1 else r)
      +(W.card-H.card)*(k-H.card))) ≤ coreAllowance n) :
    F.card ≤ n.choose 2+1 := by
  classical
  let d := if c ∈ shortCore n F r then r-1 else r
  have data x : ∃ D : Finset ℕ, x ∈ H.erase c →
      D ∈ F ∧ x ∉ D ∧ (D.erase c).card ≤ d := by
    by_cases hx : x ∈ H.erase c
    · obtain ⟨hne,hxH⟩ := mem_erase.mp hx
      have hxg := (mem_shortCore.mp (show x ∈ shortCore n F k by rwa [hH])).1
      obtain ⟨D,hD,hxD,hd⟩ := shortCore_contact (F := F) (k := r)
        hxg (fun h => hne (mem_singleton.mp (hr h)))
      refine ⟨D,fun _ => ⟨hD,hxD,?_⟩⟩
      unfold d
      split
      · rename_i h
        rw [card_erase_of_mem ((mem_shortCore.mp h).2 D hD hd)]
        omega
      · exact (card_le_card (erase_subset _ _)).trans hd
    · exact ⟨∅,fun h => (hx h).elim⟩
  choose D hD using data
  have hq := sum_le_sum (s := H.erase c) (fun x hx => (hD x hx).2.2)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_erase_of_mem hc] at hq
  have hb : 10*B.card ≤ n := by
    unfold coreAllowance at hbudget
    split at hbudget <;> split at hbudget <;> omega
  refine shared_core_count (loss := 0) hn hF hk hH hc hw hs hB hcB hb D
    (fun x hx => ⟨(hD x hx).1,(hD x hx).2.1⟩)
    (fun P hPF hP => by simpa using genuine_ap_stock_bound hF hPF hP) ?_
  rw [Nat.mul_zero,Nat.add_zero]
  apply Nat.mul_le_mul_right
  apply le_trans _ hbudget
  exact Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right hq _)) _

theorem pair_core_three_six {n c : ℕ} {F : Finset (Finset ℕ)} {W B : Finset ℕ}
    (hn : 820 ≤ n) (hF : Admissible n F) (hh : (shortCore n F 3).card = 2)
    (hr : shortCore n F 6 = {c}) (hw : W ∈ F) (hs : W.card ≤ 3)
    (hB : B ∈ F) (hcB : c ∉ B) (hb : 410*B.card ≤ 21*n) :
    F.card ≤ n.choose 2+1 := by
  have hc := shortCore_antitone (F := F) (n := n) (by decide : 3 ≤ 6)
    (show c ∈ shortCore n F 6 by simp [hr])
  refine two_level_exclusion (r := 6) hn hF (by decide : 2 ≤ 3) rfl hc hw hs
    hB hcB (by rw [hr]) ?_
  simp only [hr,mem_singleton,if_true,hh]
  unfold coreAllowance
  split <;> omega

#print axioms weighted_outside_pairs
#print axioms weighted_core_count
#print axioms core_level_budget
#print axioms singleton_three_extended
#print axioms singleton_four_from_short_row
#print axioms singleton_four_middle_hole
#print axioms shared_core_count
#print axioms two_level_exclusion
#print axioms pair_core_three_six

/-- Every short row constrains the first two threshold levels, including
when both transitions happen at the same level. -/
theorem counterexample_two_level_restrictions {n : ℕ} {F : Finset (Finset ℕ)}
    (hn : 820 ≤ n) (hF : Admissible n F) (hlarge : n.choose 2+1 < F.card) :
    ∃ r s c : ℕ, r ≤ s ∧ 6 < s ∧ s+(3*n+2)/10 < n ∧
      (shortCore n F r).card ≤ 1 ∧ (∀ j < r, 1 < (shortCore n F j).card) ∧
      shortCore n F s = ∅ ∧ c ∈ shortCore n F (s-1) ∧
      (∃ B ∈ F, c ∉ B ∧ B.card = s) ∧ (∀ A ∈ F, 36 < A.card*s) ∧
      (r ≤ 3 → 23*n < 410*s ∧ (1350 ≤ n → n < 15*s)) ∧
      (∀ k, 2 ≤ k → k < s → ∀ W ∈ F, W.card ≤ k →
        let h := (shortCore n F k).card
        coreAllowance n < (5670*s+11000*((h-1)*(if r < s then r-1 else r)
          +(W.card-h)*(k-h)))) := by
  obtain ⟨r,s,c,hrs,hs6,hu,hr,hfirst,hs,hc,⟨B,hB,hcB,hsize⟩,hm,_⟩ :=
    counterexample_core_thresholds hn hF hlarge
  have single (j : ℕ) (hj : r ≤ j) (hjs : j < s) : shortCore n F j = {c} := by
    have hcj := shortCore_antitone (by omega : j ≤ s-1) hc
    have hle := (card_le_card (shortCore_antitone (n := n) (F := F) hj)).trans hr
    exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hcj) (by simpa using hle)).symm
  have hsub : shortCore n F r ⊆ {c} := by
    by_cases h : r < s
    · intro x hx
      rwa [single r le_rfl h] at hx
    · rw [show r = s by omega,hs]
      exact empty_subset _
  refine ⟨r,s,c,hrs,hs6,hu,hr,hfirst,hs,hc,⟨B,hB,hcB,hsize⟩,hm,?_,?_⟩
  · intro h3
    have hno := mt (singleton_three_extended hn hF (single 3 h3 (by omega)) hB hcB)
      (not_le_of_gt hlarge)
    omega
  · intro k hk hks W hw hwk
    dsimp only
    have hmem : c ∈ shortCore n F r ↔ r < s := by
      constructor
      · intro h
        apply lt_of_le_of_ne hrs
        intro he
        rw [he,hs] at h
        exact not_mem_empty _ h
      · intro h
        exact shortCore_antitone (by omega : r ≤ s-1) hc
    apply lt_of_not_ge
    intro h
    apply not_le_of_gt hlarge
    refine two_level_exclusion hn hF hk rfl (shortCore_antitone (by omega : k ≤ s-1) hc)
      hw hwk hB hcB hsub ?_
    simpa only [hsize,hmem] using h

/-- No hypotheses about how the two sites are lost, or the gaps of
the triple labels. -/
theorem counterexample_pair_core_at_three {n : ℕ} {F : Finset (Finset ℕ)}
    (hn : 820 ≤ n) (hF : Admissible n F) (hlarge : n.choose 2+1 < F.card)
    (hh : (shortCore n F 3).card = 2) :
    ∃ r s : ℕ, r ≤ s ∧ 6 < s ∧ (shortCore n F r).card ≤ 1 ∧
      (∀ j < r, 1 < (shortCore n F j).card) ∧ shortCore n F s = ∅ ∧
      (shortCore n F (s-1)).Nonempty ∧
      coreAllowance n < (5670*s+11000*(if r < s then r else r+1)) ∧
      n < 47*s ∧ (r ≤ 6 → 21*n < 410*s) := by
  have hex : ∃ A ∈ F, A.card ≤ 3 := by
    by_contra! h
    have he : shortCore n F 3 = Icc 1 n := by
      ext x
      exact ⟨fun hx => (mem_shortCore.mp hx).1,fun hx =>
        mem_shortCore.mpr ⟨hx,fun A hA ha => (not_lt_of_ge ha (h A hA)).elim⟩⟩
    rw [he,Nat.card_Icc,Nat.add_sub_cancel] at hh
    omega
  obtain ⟨W,hw,hsw⟩ := hex
  obtain ⟨r,s,c,hrs,hs6,_,hr,hfirst,hs,hc,_,_,_,hbound⟩ :=
    counterexample_two_level_restrictions hn hF hlarge
  have hne : 3 < r := by
    by_contra! h
    have := (card_le_card (shortCore_antitone (n := n) (F := F) h)).trans hr
    omega
  have h := hbound 3 (by decide) (by omega) W hw hsw
  simp only [hh] at h
  have hu : coreAllowance n < (5670*s+11000*(if r < s then r else r+1)) := by
    by_cases hlt : r < s
    · rw [if_pos hlt] at h ⊢
      omega
    · rw [if_neg hlt] at h ⊢
      omega
  refine ⟨r,s,hrs,hs6,hr,hfirst,hs,⟨c,hc⟩,hu,?_⟩
  unfold coreAllowance at hu
  split at hu
  · have hb := lt_of_le_of_lt (le_max_right 327500 (501*n-102720)) hu
    clear hu h
    split at hb <;> omega
  · clear h
    split at hu <;> omega

#print axioms counterexample_two_level_restrictions
#print axioms counterexample_pair_core_at_three


/-- Large rooted progressions block every crooked charge inside them,
independently of the size of the shortest omitter. -/
theorem long_rooted_progression {n c k : ℕ} {F : Finset (Finset ℕ)}
    {W D : Finset ℕ} (hn : 820 ≤ n) (hF : Admissible n F)
    (hk : 2 ≤ k) (hcore : shortCore n F k = {c})
    (hw : W ∈ F) (hs : W.card ≤ k) (hcost : (W.card-1)*(k-1) ≤ 9)
    (hD : D ∈ F) (hcD : c ∈ D) (hap : NonemptyAP D) (hd : 47*n ≤ 50*D.card) :
    F.card ≤ n.choose 2+1 := by
  classical
  have hc := mem_shortCore.mp (show c ∈ shortCore n F k by simp [hcore])
  obtain ⟨B,hBF,hcB⟩ := hF.2 c
  let K := crookedMembers F
  let X := rootedMembers K c
  let Y := K \ X
  let P := (F \ K).filter (fun A => 3 ≤ A.card)
  let J := (F \ K).filter (fun A => ¬ 3 ≤ A.card)
  have hKF : K ⊆ F := filter_subset _ _
  have hXK : X ⊆ K := filter_subset _ _
  have hYK : Y ⊆ K := sdiff_subset
  have havoid := core_leaf_bound hn hF hcore hw hs
  have hpair : ∀ A ∈ F, A.card = 2 → c ∈ A := fun A hA h => hc.2 A hA (by omega)
  have hstock : ∀ P ⊆ F, (∀ A ∈ P, 3 ≤ A.card ∧ NonemptyAP A) →
      P.card ≤ genuineStock n := fun _ h h' => genuine_ap_stock_bound hF h h'
  have hyN := havoid Y hYK
    (fun A hA h => (mem_sdiff.mp hA).2 (mem_filter.mpr ⟨hYK hA,h⟩))
  have hP := hstock P ((filter_subset _ _).trans sdiff_subset)
    (fun A hA => ⟨(mem_filter.mp hA).2,Classical.byContradiction (fun he =>
      (mem_sdiff.mp (mem_filter.mp hA).1).2
        (mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hA).1).1,he⟩))⟩)
  have hJF : J ⊆ F := (filter_subset _ _).trans sdiff_subset
  have hJ := rooted_pairs_paid_by_omitter hF hJF hBF hcB (by
    intro A hA
    have h := rooted_card_ge_two hF (hJF hA)
    have hcontra := (mem_filter.mp hA).2
    have he : A.card = 2 := by omega
    exact ⟨hpair A (hJF hA) he,he⟩)
  have hsplit₁ : P.card+J.card = (F \ K).card := filter_card_add_filter_neg_card_eq_card _
  have hsplit₂ : (F \ K).card+K.card=F.card := card_sdiff_add_card_eq_card hKF
  have hsplit₃ : Y.card+X.card=K.card := card_sdiff_add_card_eq_card hXK
  have hB : B ⊆ Icc 1 n := fun x hx => mem_Icc.mpr (hF.1.1.1 B hBF x hx)
  have hb : B.card ≤ n := by simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card hB
  obtain ⟨Q,hQ,hq,hnc⟩ := rooted_crooked_pair_charges (c := c) hF
  have hsub : D.erase c ⊆ noncentralGround n c := by
    intro x hx
    exact mem_erase.mpr ⟨(mem_erase.mp hx).1,mem_Icc.mpr
      (hF.1.1.1 D hD x (mem_erase.mp hx).2)⟩
  have hdis : Disjoint Q ((D.erase c).powersetCard 2) := by
    apply disjoint_left.mpr
    intro R hR hRD
    exact hnc R hR ⟨D,hD,hap,insert_subset_iff.mpr
      ⟨hcD,(mem_powersetCard.mp hRD).1.trans (erase_subset _ _)⟩⟩
  have hinc : Q ∪ (D.erase c).powersetCard 2 ⊆ (noncentralGround n c).powersetCard 2 := by
    apply union_subset hQ
    intro R hR
    exact mem_powersetCard.mpr ⟨(mem_powersetCard.mp hR).1.trans hsub,(mem_powersetCard.mp hR).2⟩
  have hx := card_le_card hinc
  rw [card_union_of_disjoint hdis,hq,card_powersetCard,card_powersetCard,
    card_erase_of_mem hcD,noncentralGround,card_erase_of_mem hc.1,Nat.card_Icc,Nat.add_sub_cancel] at hx
  change X.card+(D.card-1).choose 2 ≤ (n-1).choose 2 at hx
  have hdn : D.card ≤ n := by
    have h : D ⊆ Icc 1 n := fun x hx => mem_Icc.mpr (hF.1.1.1 D hD x hx)
    simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card h
  have hxR : (X.card : ℝ)+((D.card-1).choose 2 : ℕ) ≤ ((n-1).choose 2 : ℕ) := by exact_mod_cast hx
  have hl := twice_core_choose (D.card-1)
  have hr := twice_core_choose (n-1)
  rw [Nat.cast_sub (by omega : 1 ≤ D.card),Nat.cast_one] at hl
  rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at hr
  have hdnR : (D.card : ℝ) ≤ n := by exact_mod_cast hdn
  have hdR : 47*(n : ℝ) ≤ 50*D.card := by exact_mod_cast hd
  have hx' : 50*X.card ≤ 3*n*n := by
    have hz : 50*(X.card : ℝ) ≤ 3*(n : ℝ)*n := by
      linarith only [hxR,hl,hr,hdnR,sq_nonneg ((n : ℝ)-D.card),
        mul_le_mul_of_nonneg_right hdR (show (0 : ℝ) ≤ n by positivity)]
    exact_mod_cast hz
  have hy := hyN.trans (Nat.mul_le_mul_right _ hcost)
  have hsum : 150*(F.card : ℝ) ≤ 150*(genuineStock n : ℝ)+150*n+9*n*n+2475*n := by
    exact_mod_cast (show 150*F.card ≤ 150*genuineStock n+150*n+9*n*n+2475*n by
      rw [Nat.mul_assoc 9 n n]
      rw [Nat.mul_assoc 3 n n] at hx'
      omega)
  have hnR : (820 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog := mul_le_mul_of_nonneg_right (log_half_at_820 hn) (show (0 : ℝ) ≤ n by positivity)
  have hR : 2*(F.card : ℝ) ≤ (n : ℝ)*((n : ℝ)-1)+2 := by
    linarith only [hsum,hlog,sharp_stock_bound hn,
      mul_le_mul_of_nonneg_right hnR (show (0 : ℝ) ≤ n by positivity)]
  rw [← Nat.cast_one (R := ℝ),← Nat.cast_sub (show 1 ≤ n by omega)] at hR
  have hNat : 2*F.card ≤ n*(n-1)+2 := by exact_mod_cast hR
  rw [Nat.choose_two_right]
  omega

#print axioms long_rooted_progression

end Erdos272.Nonstarred.Cutoff820
