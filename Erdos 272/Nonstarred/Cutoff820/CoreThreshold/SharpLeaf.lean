import Nonstarred.Cutoff820.CoreThreshold.Staircase
import Nonstarred.Cutoff820.CoreThreshold.StrictCore
import Nonstarred.Cutoff820.CoreThreshold.SideSlots
import Nonstarred.Cutoff820.CoreThreshold.SmallPrime

namespace Erdos272.Nonstarred.Cutoff820
open Finset

private theorem exact_charge {x b e n a : ℕ} (hb : b ≤ a) (ha : a+2 ≤ n)
    (hx : x+(n-1-b).choose 2 ≤ (n-1).choose 2+e) :
    x+b+a*(a+1)/2 ≤ e+a*n := by
  have hmono : 2*(b*n)+a*(a+1) ≤ 2*(a*n)+b*(b+1) := by
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hb
    rw [hv]
    linarith only [Nat.mul_le_mul_left v (show b+v+b+1 ≤ 2*n by omega)]
  have hquad : 2*(x+b)+b*(b+1) ≤ 2*(e+b*n)+1 := by
    let d := n-b-2
    have he : n = d+b+2 := by unfold d; omega
    rw [he,show d+b+2-1-b=d+1 by omega,show d+b+2-1=d+b+1 by omega,
      Nat.choose_two_right,Nat.choose_two_right,Nat.add_sub_cancel,Nat.add_sub_cancel] at hx
    have hh : 2*x+(d+1)*d ≤ (d+b+1)*(d+b)+2*e+1 := by omega
    rw [he]
    linarith only [hh]
  omega

def fourPairCap (n : ℕ) := if n < 886 then strictCap n else 57

private theorem charge_with_contacts {b n q x e : ℕ}
    (hn : 820 ≤ n) (hh : n < 886) (hq : q ≤ 5)
    (hb : b+2*(q-4) ≤ strictCap n)
    (hx : x+(n-1-b).choose 2 ≤ (n-1).choose 2+e) :
    x+b+q*(n+310)+strictCap n*(strictCap n+1)/2 ≤ e+strictCap n*n+4*(n+310) := by
  have hu : strictCap n ≤ 61 := by unfold strictCap; omega
  by_cases h : q ≤ 4
  · have h₁ := exact_charge (show b ≤ strictCap n by omega) (by omega : strictCap n+2 ≤ n) hx
    have h₂ := Nat.mul_le_mul_right (n+310) h
    omega
  · have h₁ := exact_charge (show b ≤ strictCap n-2 by omega)
      (by omega : strictCap n-2+2 ≤ n) hx
    let a := strictCap n-2
    have he : strictCap n = a+2 := by unfold a; omega
    change x+b+a*(a+1)/2 ≤ e+a*n at h₁
    rw [he,show q = 5 by omega]
    have h₂ : (a+2)*(a+2+1) = a*(a+1)+4*a+6 := by ring
    rw [h₂,show (a+2)*n = a*n+2*n by ring]
    omega

private theorem credit_bound {n : ℕ} (hn : 820 ≤ n) (hh : n < 886) :
    floorExceptionBound n+primeCredit n ≤ reducedExceptionBound n := by
  unfold primeCredit
  split
  · exact small_exception_saving hn (by assumption)
  · rw [Nat.add_zero]
    exact floor_exception_le_reduced (by omega)

private def interiorCredit (n c : ℕ) : ℕ :=
  if 150 < c ∧ c ≤ n-150 then sideCredit n else 0

private theorem slots_with_credit {n c : ℕ} (hn : 820 ≤ n) (hh : n < 886)
    (hc : c ∈ Icc 1 n) :
    (exceptionSlots n c n).card + interiorCredit n c + primeCredit n ≤ reducedExceptionBound n := by
  refine le_trans (Nat.add_le_add_right ?_ _) (credit_bound hn hh)
  unfold interiorCredit
  split
  · rename_i h
    exact side_slots_bound hn hh h.1 h.2
  · rw [Nat.add_zero]
    exact exception_slots_floor_bound hc

private theorem bonus_charge {b n q x e bonus : ℕ}
    (hn : 820 ≤ n) (hh : n < 886) (hq : q ≤ 5)
    (hb : b+2*(q-4) ≤ strictCap n ∨ (q = 4 ∧ b ≤ strictCap n+1 ∧ bonus = 880))
    (hx : x+(n-1-b).choose 2 ≤ (n-1).choose 2+e) :
    x+b+q*(n+310)+strictCap n*(strictCap n+1)/2 ≤ e+strictCap n*n+4*(n+310)+bonus := by
  rcases hb with h | ⟨rfl,h,rfl⟩
  · exact (charge_with_contacts hn hh hq h hx).trans (Nat.le_add_right _ _)
  have hu : 57 ≤ strictCap n ∧ strictCap n ≤ 61 := by unfold strictCap; omega
  have hc := exact_charge h (by omega : strictCap n+1+2 ≤ n) hx
  rw [show (strictCap n+1)*(strictCap n+1+1) =
      strictCap n*(strictCap n+1)+2*strictCap n+2 by ring,
      show (strictCap n+1)*n = strictCap n*n+n by ring] at hc
  omega

private theorem short_window_count {n c q bonus : ℕ} {F : Finset (Finset ℕ)} {B : Finset ℕ}
    (hn : 820 ≤ n) (hh : n < 886) (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hpair : ∀ A ∈ F, A.card = 2 → c ∈ A)
    (hBF : B ∈ F) (hcB : c ∉ B) (hq : q ≤ 5)
    (hcap : B.card+2*(q-4) ≤ strictCap n ∨ (q = 4 ∧ B.card ≤ strictCap n+1 ∧ bonus = 880))
    (havoid : ∀ Y ⊆ crookedMembers F, (∀ A ∈ Y, c ∉ A) → 6*Y.card ≤ q*(6*(n+310)))
    (hstock : ∀ P ⊆ F, (∀ A ∈ P, 3 ≤ A.card ∧ NonemptyAP A) →
      P.card+2829+sideCredit n+bonus ≤ genuineStock n+interiorCredit n c) :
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
  have hcharge := bonus_charge hn hh hq hcap hxN
  have hslots := slots_with_credit hn hh hc
  have htotal := strict_floor hn hh
  have hy : Y.card ≤ q*(n+310) := by linarith only [hyN]
  omega

private theorem middle_budget {n b q : ℕ} (hn : 886 ≤ n) (hh : n ≤ 900)
    (hq : q ≤ 5) (hb : b+2*(q-4) ≤ 57) :
    5670*b*n+1000*(q*(6*(n+310))) ≤ coreAllowance n*n+6000*2737 := by
  have hbase : 341166 ≤ coreAllowance n := by
    unfold coreAllowance
    rw [if_pos (by omega : n < 1350)]
    exact le_trans (by omega) (le_max_right _ _)
  have hu : 5670*b+6000*q ≤ 347190 := by omega
  linarith only [Nat.mul_le_mul_right n hu,Nat.mul_le_mul_right n hbase,hh,hq]

private theorem late_budget {n b q : ℕ} (hn : 901 ≤ n) (hq : q ≤ 5)
    (hb : b+2*(q-4) ≤ 57) :
    5670*b*n+1000*(q*(11*n)) ≤ coreAllowance n*n+6000*2829 := by
  have hu : 5670*b+11000*q ≤ 367190 := by omega
  unfold coreAllowance
  split
  · have hm := Nat.mul_le_mul_right n (le_max_right 327500 (501*n-102720))
    have hs := congrArg (fun k => k*n) (Nat.sub_add_cancel (show 102720 ≤ 501*n by omega))
    have ht : 1802*n ≤ n*n+901*901 := by linarith only [two_mul_le_add_sq n 901]
    linarith only [Nat.mul_le_mul_right n hu,hm,hs,ht,hn]
  · have hd : 5670*b+11000*q ≤ 433*n-27600 := by omega
    linarith only [Nat.mul_le_mul_right n hd]

theorem five_contact_exclusion {n k c r q : ℕ} {F : Finset (Finset ℕ)}
    {W B H : Finset ℕ} (hn : 820 ≤ n) (hF : Admissible n F)
    (hk : 2 ≤ k) (hH : shortCore n F k = H) (hc : c ∈ H)
    (hw : W ∈ F) (hs : W.card ≤ k) (hr : shortCore n F r = {c})
    (hB : B ∈ F) (hcB : c ∉ B)
    (hq : (H.card-1)*(r-1)+(W.card-H.card)*(k-H.card) ≤ q) (hq5 : q ≤ 5)
    (hb : B.card+2*(q-4) ≤ fourPairCap n) :
    F.card ≤ n.choose 2+1 := by
  unfold fourPairCap at hb
  by_cases hu : n ≤ 900
  swap
  · rw [if_neg (by omega : ¬n < 886)] at hb
    exact exclusion_at_cost_plus (cost := 11*n) hn hF hk hH hc hw hs hr hB hcB hq
      (by omega) (fun h => crooked_fixed_pair_scaled hn hF h) (by omega)
      (Or.inr ⟨hq5,late_budget (by omega) hq5 hb⟩)
  by_cases hh : n < 886
  swap
  · rw [if_neg hh] at hb
    exact exclusion_at_cost (cost := 6*(n+310)) hn hF hk hH hc hw hs hr hB hcB hq
      (by omega) (fun h => strict_pair_cost hu hF h) (by omega)
      (Or.inr ⟨hq5,middle_budget (by omega) hu hq5 hb⟩)
  rw [if_pos hh] at hb
  have hcg := mem_shortCore.mp (show c ∈ shortCore n F k by rwa [hH])
  have hp : ∀ A ∈ F, A.card = 2 → c ∈ A := fun A ha e => hcg.2 A ha (by omega)
  have hy Y hY ha := (contact_at_cost (cost := 6*(n+310)) hF
    (fun h => strict_pair_cost hu hF h) hH hc hw hs hr Y hY ha).trans
      (Nat.mul_le_mul_right _ hq)
  by_contra! hlarge
  have hroot : ∀ A ∈ F, A.card < 50 → c ∈ A := by
    intro A hA h
    apply Classical.byContradiction
    intro hca
    apply not_le_of_gt hlarge
    refine uniform_contact_exclusion hn hF hk hH hc hw hs hr hA hca hq (by omega) ?_
    exact Or.inl (Or.inl (by omega))
  apply not_le_of_gt hlarge
  refine short_window_count (bonus := 0) hn hh hF hcg.1 hp hB hcB hq5 (Or.inl hb) hy ?_
  intro P hP ha
  rw [Nat.add_zero]
  unfold interiorCredit
  split
  swap
  · rename_i he
    rw [Nat.add_zero,Nat.add_assoc]
    apply edge_stock_loss (z := 50) hn hF (by decide) le_rfl (by omega) _ hroot hP ha
    unfold sideCredit
    split_ifs <;> decide
  apply Nat.add_le_add_right
  have hcost : 1000*(2*20*n+(134-20 : ℕ)^2) ≤ 69*n*n := by
    linarith only [Nat.mul_le_mul_right n hn,hn]
  refine counterexample_stock_loss (q := q) (z := 44) (loss := 2829) (p := 20)
    (t := 134) hn hF hlarge (by omega) (by omega) (by decide) le_rfl le_rfl
    (by decide) (by decide) (Or.inl ⟨hq5,hcost⟩) (fun A hA h => hroot A hA (by omega)) ?_ hP ha
  exact fun Y hY h => (hy Y hY h).trans (Nat.mul_le_mul_left q (by omega))

theorem four_contact_window {n k c r : ℕ} {F : Finset (Finset ℕ)}
    {W B H : Finset ℕ} (hn : 820 ≤ n) (hh : n < 886) (hF : Admissible n F)
    (hk : 2 ≤ k) (hH : shortCore n F k = H) (hc : c ∈ H)
    (hw : W ∈ F) (hs : W.card ≤ k) (hr : shortCore n F r = {c})
    (hB : B ∈ F) (hcB : c ∉ B)
    (hq : (H.card-1)*(r-1)+(W.card-H.card)*(k-H.card) ≤ 4)
    (hb : B.card ≤ strictCap n+1) :
    F.card ≤ n.choose 2+1 := by
  have hcg := mem_shortCore.mp (show c ∈ shortCore n F k by rwa [hH])
  have hp : ∀ A ∈ F, A.card = 2 → c ∈ A := fun A ha e => hcg.2 A ha (by omega)
  have hy Y hY ha := (contact_at_cost (cost := 6*(n+310)) hF
    (fun h => strict_pair_cost (by omega) hF h) hH hc hw hs hr Y hY ha).trans
      (Nat.mul_le_mul_right _ hq)
  by_contra! hlarge
  have hroot : ∀ A ∈ F, A.card < 58 → c ∈ A := by
    intro A hA h
    apply Classical.byContradiction
    intro hca
    apply not_le_of_gt hlarge
    refine five_contact_exclusion hn hF hk hH hc hw hs hr hA hca hq (by decide) ?_
    unfold fourPairCap strictCap
    split <;> omega
  apply not_le_of_gt hlarge
  refine short_window_count (bonus := 880) (q := 4) hn hh hF hcg.1 hp hB hcB (by decide)
    (Or.inr ⟨rfl,hb,rfl⟩) hy ?_
  intro P hP ha
  unfold interiorCredit
  split
  · rename_i hmid
    have ht := staircase_loss (q := 4) hn hF hlarge (by decide) hmid
      (fun A hA h => hroot A hA (by omega))
      (fun Y hY h => (hy Y hY h).trans (Nat.mul_le_mul_left 4 (by omega))) hP ha
    omega
  · rename_i hmid
    have ht := edge_loss_58 hn hF (by omega) hroot hP ha
    have hsav : sideCredit n ≤ 760 := by unfold sideCredit; split_ifs <;> decide
    omega

theorem singleton_three_58_window {n c : ℕ} {F : Finset (Finset ℕ)} {B : Finset ℕ}
    (hn : 820 ≤ n) (hh : n < 886) (hF : Admissible n F) (hcore : shortCore n F 3 = {c})
    (hB : B ∈ F) (hcB : c ∉ B) (hb : B.card ≤ strictCap n+1) :
    F.card ≤ n.choose 2+1 := by
  obtain ⟨W,hw,hs⟩ := exists_small_row_at_first_contact (n := n) (F := F)
    (r := 3) (by omega) (by simp [hcore])
  refine four_contact_window hn hh hF (by decide : 2 ≤ 3)
    hcore (mem_singleton_self c) hw hs hcore hB hcB ?_ hb
  rw [card_singleton]
  omega

theorem singleton_three_57 {n c : ℕ} {F : Finset (Finset ℕ)} {B : Finset ℕ}
    (hn : 820 ≤ n) (hF : Admissible n F) (hcore : shortCore n F 3 = {c})
    (hB : B ∈ F) (hcB : c ∉ B) (hb : B.card ≤ fourPairCap n) :
    F.card ≤ n.choose 2+1 := by
  obtain ⟨W,hw,hs⟩ := exists_small_row_at_first_contact (n := n) (F := F)
    (r := 3) (by omega) (by simp [hcore])
  refine five_contact_exclusion (q := 4) hn hF (by decide : 2 ≤ 3)
    hcore (mem_singleton_self c) hw hs hcore hB hcB ?_ (by decide) (by omega)
  rw [card_singleton]
  omega

theorem singleton_three_leaf {n c : ℕ} {F : Finset (Finset ℕ)} {B : Finset ℕ}
    (hn : 820 ≤ n) (hF : Admissible n F) (hcore : shortCore n F 3 = {c})
    (hBF : B ∈ F) (hcB : c ∉ B)
    (hb : B.card ≤ 54 ∨ (n < 886 ∧ B.card ≤ leafCap n) ∨ 820*B.card ≤ 50*n) :
    F.card ≤ n.choose 2+1 := by
  by_cases h : 820*B.card ≤ 50*n
  · exact singleton_three_53 hn hF hcore hBF hcB (Or.inr h)
  apply singleton_three_57 hn hF hcore hBF hcB
  unfold fourPairCap
  simp only [strictCap]
  unfold leafCap at hb
  split <;> omega

theorem shared_three_five {n c r : ℕ} {F : Finset (Finset ℕ)} {B : Finset ℕ}
    (hn : 820 ≤ n) (hF : Admissible n F) (hh : (shortCore n F 3).card = 2)
    (h3 : 3 ≤ r) (hr : shortCore n F r = {c}) (h5 : r ≤ 5)
    (hB : B ∈ F) (hcB : c ∉ B) (hb : B.card+2*(r-4) ≤ fourPairCap n) :
    F.card ≤ n.choose 2+1 := by
  have hex : ∃ A ∈ F, A.card ≤ 3 := by
    by_contra! h
    have he : shortCore n F 3 = Icc 1 n := by
      ext x
      exact ⟨fun hx => (mem_shortCore.mp hx).1,fun hx =>
        mem_shortCore.mpr ⟨hx,fun A hA ha => (not_lt_of_ge ha (h A hA)).elim⟩⟩
    rw [he,Nat.card_Icc,Nat.add_sub_cancel] at hh
    omega
  obtain ⟨W,hw,hs⟩ := hex
  have hc := shortCore_antitone h3 (show c ∈ shortCore n F r by simp [hr])
  refine five_contact_exclusion hn hF (by decide : 2 ≤ 3) rfl hc hw hs hr hB hcB ?_ h5 hb
  rw [hh]
  omega

#print axioms four_contact_window
#print axioms singleton_three_58_window
#print axioms shared_three_five
#print axioms singleton_three_leaf
#print axioms singleton_three_57
#print axioms five_contact_exclusion
end Erdos272.Nonstarred.Cutoff820
