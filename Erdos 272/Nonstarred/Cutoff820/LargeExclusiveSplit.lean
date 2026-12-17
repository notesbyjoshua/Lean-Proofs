import Nonstarred.Cutoff820.ShortTransversalStock
import Nonstarred.Cutoff820.OddGapCapacity
import Nonstarred.Cutoff820.DistinctPrimeGap
import Nonstarred.Cutoff820.TwelveGap
import Nonstarred.Cutoff820.GenuineStock
import Nonstarred.OneSidedAssemblyLean.ExceptionOwners
import Nonstarred.OneSidedAssemblyLean.PrimeReciprocal

namespace Erdos272.Nonstarred.Cutoff820

open Finset

noncomputable def longGenuineRows (F : Finset (Finset ℕ)) : Finset (Finset ℕ) := by
  classical
  exact F.filter (fun A => NonemptyAP A ∧ 9 ≤ A.card)

noncomputable def exclusiveCrookedRows (F : Finset (Finset ℕ)) (u v : ℕ) : Finset (Finset ℕ) := by
  classical
  exact F.filter (fun A => ¬ NonemptyAP A ∧ (u ∈ A ∨ v ∈ A) ∧ ¬ (u ∈ A ∧ v ∈ A))

def FixedPairGap (m : ℕ) : Prop :=
  Odd m ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ m = p*q) ∨
    (∃ p k : ℕ, p.Prime ∧ m = 2*p^k) ∨
    (∃ p a b : ℕ, p.Prime ∧ 5 ≤ p ∧ m = 2^a*p^b) ∨
    (∃ p k : ℕ, p.Prime ∧ 47 ≤ p ∧ m = 12*p^k) ∨ m = 12

theorem fixed_pair_verified_gap_board_bound {n u v : ℕ} {U : Finset ℕ}
    {F S : Finset (Finset ℕ)} (hF : Admissible n F) (hSF : S ⊆ F)
    (huv : u < v) (hgap : FixedPairGap (v-u)) (hu : u ∈ U) (hv : v ∈ U)
    (hU : ∀ A ∈ S, A ⊆ U) (hpair : ∀ A ∈ S, u ∈ A ∧ v ∈ A)
    (hNA : ∀ A ∈ S, ¬ NonemptyAP A) : S.card ≤ U.card-2 := by
  rcases hgap with ho | ⟨p,q,hp,hq,hpq,he⟩ | ⟨p,k,hp,he⟩ | ⟨p,a,b,hp,h5,he⟩ | ⟨p,k,hp,h47,he⟩ | h12
  · exact fixed_pair_odd_gap_board_bound hF hSF huv ho hu hv hU hpair hNA
  · exact fixed_pair_distinct_prime_gap_board_bound hF hSF huv hp hq hpq he hu hv hU hpair hNA
  · by_cases h2 : p = 2
    · subst p
      rw [← pow_succ'] at he
      exact fixed_pair_prime_power_gap_board_bound hF hSF huv hp he hu hv hU hpair hNA
    by_cases h3 : p = 3
    · subst p
      exact fixed_pair_twice_three_power_gap_board_bound hF hSF huv he hu hv hU hpair hNA
    have h5 : 5 ≤ p := by
      have hpos := hp.two_le
      have hodd := hp.eq_two_or_odd.resolve_left h2
      omega
    exact fixed_pair_twice_large_prime_power_gap_board_bound hF hSF huv hp h5 he hu hv hU hpair hNA
  · exact fixed_pair_two_and_odd_prime_powers_gap_board_bound hF hSF huv hp h5 he hu hv
      hU hpair hNA
  · exact fixed_pair_twelve_times_large_prime_power_board_bound hF hSF huv hp h47 he hu hv
      hU hpair hNA
  · exact fixed_pair_gap_twelve_board_bound hF hSF huv h12 hu hv hU hpair hNA

/-- The family split before the exclusive crooked-row estimate in (14.8). -/
theorem large_exclusive_family_split {n u v : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F) (huv : u < v) (hu : u ∈ Icc 1 n) (hv : v ∈ Icc 1 n)
    (hcover : ∀ A ∈ F, u ∈ A ∨ v ∈ A)
    (hminU : ∀ A ∈ F, u ∉ A → 9 ≤ A.card)
    (hminV : ∀ A ∈ F, v ∉ A → 9 ≤ A.card)
    (hgap : FixedPairGap (v-u)) :
    F.card ≤ n-2+84+(longGenuineRows F).card+(exclusiveCrookedRows F u v).card := by
  classical
  let C := F.filter (fun A => ¬ NonemptyAP A ∧ u ∈ A ∧ v ∈ A)
  let P := F.filter (fun A => NonemptyAP A ∧ A.card < 9)
  let G := longGenuineRows F
  let X := exclusiveCrookedRows F u v
  have hCF : C ⊆ F := filter_subset _ _
  have hground A (hA : A ∈ C) : A ⊆ Icc 1 n :=
    fun z hz => mem_Icc.mpr (hF.1.1.1 A (hCF hA) z hz)
  have hpairs A (hA : A ∈ C) : u ∈ A ∧ v ∈ A := (mem_filter.mp hA).2.2
  have hcrooked A (hA : A ∈ C) : ¬ NonemptyAP A := (mem_filter.mp hA).2.1
  have hC : C.card ≤ n-2 := by
    have h := fixed_pair_verified_gap_board_bound hF hCF huv hgap hu hv hground hpairs hcrooked
    simpa only [Nat.card_Icc,Nat.add_sub_cancel] using h
  have hP : P.card ≤ 84 :=
    short_genuine_stock_for_large_exclusive_minima huv (filter_subset _ _) hminU hminV
      (fun _ h => (mem_filter.mp h).2)
  have hsub : F ⊆ C ∪ P ∪ G ∪ X := by
    intro A hA
    by_cases hAP : NonemptyAP A
    · by_cases hsize : A.card < 9
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hA,hAP,hsize⟩)))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hA,hAP,Nat.le_of_not_gt hsize⟩))
    · by_cases hboth : u ∈ A ∧ v ∈ A
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hA,hAP,hboth⟩)))
      · exact mem_union_right _ (mem_filter.mpr ⟨hA,hAP,hcover A hA,hboth⟩)
  have hcount : F.card ≤ C.card+P.card+G.card+X.card := by
    refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right ?_ _))
    exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  exact hcount.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hC hP) _) _)

private noncomputable def exclusiveAt (F : Finset (Finset ℕ)) (u v : ℕ) : Finset (Finset ℕ) := by
  classical
  exact F.filter fun A => ¬ NonemptyAP A ∧ u ∈ A ∧ v ∉ A

def orderedContactBudget (n omitted : ℕ) (B : Finset ℕ) : ℕ :=
  ∑ z ∈ B.erase omitted, (n-3-((B.erase omitted).filter (· < z)).card)

private theorem exclusive_contact_sum_bound {n u v : ℕ} {F : Finset (Finset ℕ)} {B : Finset ℕ}
    (hF : Admissible n F) (hu : u ∈ Icc 1 n) (hv : v ∈ Icc 1 n) (huv : u ≠ v)
    (hB : B ∈ F) (hBu : u ∉ B)
    (hgap : ∀ z ∈ B.erase v, FixedPairGap (max u z - min u z)) :
    (exclusiveAt F u v).card ≤ orderedContactBudget n v B := by
  classical
  let V := (Icc 1 n).erase v
  let Z := B.erase v
  let P := fun z => Z.filter (· < z)
  let E := exclusiveAt F u v
  let T := fun z => E.filter fun A => z ∈ A ∧ Disjoint A (P z)
  have hcover : E ⊆ (B.erase v).biUnion T := by
    intro A hA
    obtain ⟨hAF,_,hAu,hAv⟩ := mem_filter.mp hA
    have hne : A ≠ B := fun he => hBu (he ▸ hAu)
    have hAP := hF.1.1.2 A hAF B hB hne
    have hnon : (A ∩ Z).Nonempty := by
      obtain ⟨z,hz⟩ := nonempty_iff_ne_empty.mpr (nonemptyAP_ne_empty hAP)
      obtain ⟨hzA,hzB⟩ := mem_inter.mp hz
      exact ⟨z,mem_inter.mpr ⟨hzA,mem_erase.mpr ⟨fun he => hAv (he ▸ hzA),hzB⟩⟩⟩
    let z := (A ∩ Z).min' hnon
    have hz : z ∈ A ∩ Z := min'_mem _ _
    refine mem_biUnion.mpr ⟨z,(mem_inter.mp hz).2,mem_filter.mpr ⟨hA,(mem_inter.mp hz).1,?_⟩⟩
    rw [disjoint_left]
    intro w hwA hwP
    obtain ⟨hwZ,hlt⟩ := mem_filter.mp hwP
    exact (not_lt_of_ge (min'_le (A ∩ Z) w (mem_inter.mpr ⟨hwA,hwZ⟩))) hlt
  have hlocal z (hz : z ∈ Z) : (T z).card ≤ n-3-(P z).card := by
    let U := V \ P z
    have hzu : u ≠ z := fun he => hBu (he.symm ▸ (mem_erase.mp hz).2)
    have hzu' : min u z < max u z := by omega
    have hUz : z ∈ U := mem_sdiff.mpr ⟨mem_erase.mpr
      ⟨(mem_erase.mp hz).1,mem_Icc.mpr (hF.1.1.1 B hB z (mem_erase.mp hz).2)⟩,
      fun h => (lt_irrefl z) (mem_filter.mp h).2⟩
    have hUu : u ∈ U := mem_sdiff.mpr
      ⟨mem_erase.mpr ⟨huv,hu⟩,fun h => hBu (mem_erase.mp (mem_filter.mp h).1).2⟩
    have hmin : min u z ∈ U := by
      rcases le_total u z with h | h
      · simpa only [min_eq_left h] using hUu
      · simpa only [min_eq_right h] using hUz
    have hmax : max u z ∈ U := by
      rcases le_total u z with h | h
      · simpa only [max_eq_right h] using hUz
      · simpa only [max_eq_left h] using hUu
    have hsub : T z ⊆ F := (filter_subset _ _).trans (filter_subset _ _)
    have hground : ∀ A ∈ T z, A ⊆ U := by
      intro A hA w hw
      obtain ⟨hAE,_,hdis⟩ := mem_filter.mp hA
      obtain ⟨_,_,_,hAv⟩ := mem_filter.mp hAE
      exact mem_sdiff.mpr ⟨mem_erase.mpr
        ⟨fun he => hAv (he ▸ hw),mem_Icc.mpr (hF.1.1.1 A (hsub hA) w hw)⟩,
        fun h => disjoint_left.mp hdis hw h⟩
    have hpairs : ∀ A ∈ T z, min u z ∈ A ∧ max u z ∈ A := by
      intro A hA
      have hAu := (mem_filter.mp (mem_filter.mp hA).1).2.2.1
      have hAz := (mem_filter.mp hA).2.1
      rcases le_total u z with h | h
      · simpa only [min_eq_left h,max_eq_right h] using And.intro hAu hAz
      · simpa only [min_eq_right h,max_eq_left h] using And.intro hAz hAu
    have hc := fixed_pair_verified_gap_board_bound hF hsub hzu' (hgap z hz) hmin hmax hground
      hpairs (fun _ hA => (mem_filter.mp (mem_filter.mp hA).1).2.1)
    have hPV : P z ⊆ V := by
      intro w hw
      obtain ⟨hwz,hwB⟩ := mem_erase.mp (mem_filter.mp hw).1
      exact mem_erase.mpr ⟨hwz,mem_Icc.mpr (hF.1.1.1 B hB w hwB)⟩
    have hsize : U.card + (P z).card = n-1 := by
      rw [show U.card + (P z).card = V.card from card_sdiff_add_card_eq_card hPV]
      simp [V,card_erase_of_mem hv]
    omega
  exact (card_le_card hcover).trans (card_biUnion_le.trans (sum_le_sum hlocal))

private theorem orderedContactBudget_le {n v : ℕ} {B : Finset ℕ} (hv : v ∈ B) :
    orderedContactBudget n v B ≤ (B.card-1)*(n-3) := by
  unfold orderedContactBudget
  rw [← card_erase_of_mem hv]
  calc
    _ ≤ ∑ _ ∈ B.erase v, (n-3) := sum_le_sum (fun _ _ => Nat.sub_le _ _)
    _ = _ := sum_const_nat (fun _ _ => rfl)

/-- First contact excludes the absent anchor and every earlier witness site. -/
theorem exclusive_crooked_ordered_contact_bound {n u v : ℕ} {F : Finset (Finset ℕ)} {B C : Finset ℕ}
    (hF : Admissible n F) (hu : u ∈ Icc 1 n) (hv : v ∈ Icc 1 n) (huv : u ≠ v)
    (hB : B ∈ F) (hBu : u ∉ B)
    (hC : C ∈ F) (hCv : v ∉ C)
    (hBGap : ∀ z ∈ B.erase v, FixedPairGap (max u z - min u z))
    (hCGap : ∀ z ∈ C.erase u, FixedPairGap (max v z - min v z)) :
    (exclusiveCrookedRows F u v).card ≤ orderedContactBudget n v B+orderedContactBudget n u C := by
  classical
  have hsub : exclusiveCrookedRows F u v ⊆ exclusiveAt F u v ∪ exclusiveAt F v u := by
    intro A hA
    obtain ⟨hAF,hNA,hAnchor,hNo⟩ := mem_filter.mp hA
    rcases hAnchor with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hAF,hNA,h,fun hv => hNo ⟨h,hv⟩⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hAF,hNA,h,fun hu => hNo ⟨hu,h⟩⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (exclusive_contact_sum_bound hF hu hv huv hB hBu hBGap)
      (exclusive_contact_sum_bound hF hv hu huv.symm hC hCv hCGap)))

theorem exclusive_crooked_contact_bound {n u v : ℕ} {F : Finset (Finset ℕ)} {B C : Finset ℕ}
    (hF : Admissible n F) (hu : u ∈ Icc 1 n) (hv : v ∈ Icc 1 n) (huv : u ≠ v)
    (hB : B ∈ F) (hBu : u ∉ B) (hBv : v ∈ B)
    (hC : C ∈ F) (hCv : v ∉ C) (hCu : u ∈ C)
    (hBGap : ∀ z ∈ B.erase v, FixedPairGap (max u z - min u z))
    (hCGap : ∀ z ∈ C.erase u, FixedPairGap (max v z - min v z)) :
    (exclusiveCrookedRows F u v).card ≤ ((B.card-1)+(C.card-1))*(n-3) := by
  rw [Nat.add_mul]
  exact (exclusive_crooked_ordered_contact_bound hF hu hv huv hB hBu hC hCv hBGap hCGap).trans
    (Nat.add_le_add (orderedContactBudget_le hBv) (orderedContactBudget_le hCu))

/-- The one-line stock in (14.8), on boards large enough for the whole length cutoff. -/
def oneLineStockNine (n : ℕ) : ℕ := ((n+1)/2)*(n/2+1)-36

theorem exclusive_crooked_bound_of_small_omitters {n u v : ℕ} {F : Finset (Finset ℕ)}
    {B C : Finset ℕ} (hn : 820 ≤ n) (hF : Admissible n F)
    (hu : u ∈ Icc 1 n) (hv : v ∈ Icc 1 n) (huv : u ≠ v)
    (hB : B ∈ F) (hBu : u ∉ B) (hBv : v ∈ B)
    (hC : C ∈ F) (hCv : v ∉ C) (hCu : u ∈ C)
    (hBGap : ∀ z ∈ B.erase v, FixedPairGap (max u z - min u z))
    (hCGap : ∀ z ∈ C.erase u, FixedPairGap (max v z - min v z))
    (hsmall : 12*((B.card-1)+(C.card-1)) ≤ n) :
    (exclusiveCrookedRows F u v).card ≤
      (2*(n-2).choose 2+5*(n-1)+7*n-2*oneLineStockNine n)/6 := by
  refine (exclusive_crooked_contact_bound hF hu hv huv hB hBu hBv hC hCv hCu hBGap hCGap).trans ?_
  let w := (B.card-1)+(C.card-1)
  change 12*w ≤ n at hsmall
  change w*(n-3) ≤ _
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ n by omega)
  have hW : 12*(w*t) ≤ (t+3)*t := by
    rw [← Nat.mul_assoc,show t+3 = 3+t by omega]
    exact Nat.mul_le_mul_right t hsmall
  have hS : 4*oneLineStockNine (3+t) ≤ (t+4)*(t+5) := by
    unfold oneLineStockNine
    set a := (3+t+1)/2
    set b := (3+t)/2+1
    calc
      4*(a*b-36) ≤ 4*(a*b) := Nat.mul_le_mul_left _ (Nat.sub_le ..)
      _ = (2*a)*(2*b) := by ring
      _ ≤ (t+4)*(t+5) := Nat.mul_le_mul (by dsimp [a]; omega) (by dsimp [b]; omega)
  have hk : 2*(3+t-2).choose 2 + 1 ≥ (t+1)*t := by
    rw [show 3+t-2=t+1 by omega,Nat.choose_two_right,Nat.add_sub_cancel]
    omega
  have hpoly : 2*((t+3)*t)+2*((t+4)*(t+5))+4 ≤
      4*((t+1)*t)+4*(5*(3+t-1)+7*(3+t)) := by
    rw [show 3+t-1=t+2 by omega]
    nlinarith only [Nat.zero_le t]
  rw [show 3+t-3=t by omega]
  omega

private theorem long_genuine_stock_bound {n : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F) : (longGenuineRows F).card ≤ genuineStockAtLeast n 8 := by
  classical
  apply genuine_ap_stock_at_least_bound (by decide) hF (filter_subset _ _)
  intro A hA
  obtain ⟨_,hAP,hcard⟩ := mem_filter.mp hA
  exact ⟨hcard,hAP⟩

/-- Use the genuine stock for length at least nine and the actual ordered
contact budgets on the two boards with opposite anchors deleted. -/
theorem large_exclusive_family_ordered_stock_bound {n u v : ℕ} {F : Finset (Finset ℕ)}
    {B C : Finset ℕ} (hF : Admissible n F) (huv : u < v)
    (hu : u ∈ Icc 1 n) (hv : v ∈ Icc 1 n) (hgap : FixedPairGap (v-u))
    (hcover : ∀ A ∈ F, u ∈ A ∨ v ∈ A)
    (hminU : ∀ A ∈ F, u ∉ A → 9 ≤ A.card)
    (hminV : ∀ A ∈ F, v ∉ A → 9 ≤ A.card)
    (hB : B ∈ F) (hBu : u ∉ B) (hC : C ∈ F) (hCv : v ∉ C)
    (hBGap : ∀ z ∈ B.erase v, FixedPairGap (max u z - min u z))
    (hCGap : ∀ z ∈ C.erase u, FixedPairGap (max v z - min v z)) :
    F.card ≤ n-2+84+genuineStockAtLeast n 8+
      (orderedContactBudget n v B+orderedContactBudget n u C) := by
  classical
  have hG := long_genuine_stock_bound hF
  have hX := exclusive_crooked_ordered_contact_bound hF hu hv huv.ne hB hBu hC hCv hBGap hCGap
  have hmain := large_exclusive_family_split hF huv hu hv hcover hminU hminV hgap
  omega

theorem large_exclusive_family_14_8_of_small_omitters {n u v : ℕ}
    {F : Finset (Finset ℕ)} {B C : Finset ℕ} (hn : 820 ≤ n) (hF : Admissible n F)
    (huv : u < v) (hu : u ∈ Icc 1 n) (hv : v ∈ Icc 1 n) (hgap : FixedPairGap (v-u))
    (hcover : ∀ A ∈ F, u ∈ A ∨ v ∈ A)
    (hminU : ∀ A ∈ F, u ∉ A → 9 ≤ A.card)
    (hminV : ∀ A ∈ F, v ∉ A → 9 ≤ A.card)
    (hB : B ∈ F) (hBu : u ∉ B) (hC : C ∈ F) (hCv : v ∉ C)
    (hBGap : ∀ z ∈ B.erase v, FixedPairGap (max u z - min u z))
    (hCGap : ∀ z ∈ C.erase u, FixedPairGap (max v z - min v z))
    (hsmall : 12*((B.card-1)+(C.card-1)) ≤ n) :
    F.card ≤ n-1+84+genuineStockAtLeast n 8+
      (2*(n-2).choose 2+5*(n-1)+7*n-2*oneLineStockNine n)/6 := by
  classical
  have hG := long_genuine_stock_bound hF
  have hX := exclusive_crooked_bound_of_small_omitters hn hF hu hv huv.ne
    hB hBu ((hcover B hB).resolve_left hBu) hC hCv ((hcover C hC).resolve_right hCv)
    hBGap hCGap hsmall
  have hmain := large_exclusive_family_split hF huv hu hv hcover hminU hminV hgap
  omega

#print axioms large_exclusive_family_ordered_stock_bound
#print axioms large_exclusive_family_14_8_of_small_omitters

private theorem one_line_nine_lower {n : ℕ} (hn : 820 ≤ n) :
    (n+1)^2 ≤ 4*oneLineStockNine n+145 := by
  let L := (n+1)/2
  let R := n/2+1
  have hL : 36 ≤ L := by dsimp [L]; omega
  have hR : 1 ≤ R := by dsimp [R]; omega
  have hLR := (Nat.mul_le_mul hL hR)
  have he : oneLineStockNine n+36 = L*R := Nat.sub_add_cancel (show 36 ≤ L*R by simpa only [Nat.mul_one] using hLR)
  have hp : (n+1)^2 ≤ 4*(L*R)+1 := by
    have hmul : 4*(L*R) = (2*L)*(2*R) := by ring
    rw [hmul]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have hl : 2*L = n := by dsimp [L]; omega
      have hr : 2*R = n+2 := by dsimp [R]; omega
      rw [hl,hr,show n*(n+2)+1 = (n+1)^2 by ring]
    · have hl : 2*L = n+1 := by dsimp [L]; omega
      have hr : 2*R = n+1 := by dsimp [R]; omega
      rw [hl,hr,pow_two]
      exact Nat.le_succ _
  omega

private theorem crooked_quotient_upper {n : ℕ} (hn : 820 ≤ n) :
    12*((2*(n-2).choose 2+5*(n-1)+7*n-2*oneLineStockNine n)/6) ≤ n^2+12*n+156 := by
  have hline := one_line_nine_lower hn
  let A := 2*(n-2).choose 2+5*(n-1)+7*n
  let S := oneLineStockNine n
  change 12*((A-2*S)/6) ≤ _
  have hA : A ≤ n^2+7*n+1 := by
    have hk : 2*(n-2).choose 2 ≤ (n-2)*(n-3) := by
      rw [Nat.choose_two_right,show n-2-1=n-3 by omega]
      omega
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show 3 ≤ n by omega)
    have hp : (n-2)*(n-3)+5*(n-1)+7*n = n^2+7*n+1 := by
      rw [ht,show 3+t-2=t+1 by omega,show 3+t-3=t by omega,show 3+t-1=t+2 by omega]
      ring
    exact (Nat.add_le_add_right (Nat.add_le_add_right hk _) _).trans_eq hp
  by_cases hS : 2*S ≤ A
  · have hdiv := Nat.div_mul_le_self (A-2*S) 6
    have hs : (n+1)^2 = n^2+2*n+1 := by ring
    change (n+1)^2 ≤ 4*S+145 at hline
    rw [hs] at hline
    omega
  · rw [Nat.sub_eq_zero_of_le (by omega : A ≤ 2*S)]
    simp

private theorem log_410_le_six_point_one : Real.log (410 : ℝ) ≤ 61/10 := by
  have h : (410 : ℚ) ≤ ∑ i ∈ range 27, (61/10 : ℚ)^i/i.factorial := by decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hr
  have he := hr.trans (Real.sum_le_exp_of_nonneg (x := 61/10) (by norm_num) 27)
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 410),Real.exp_le_exp] at he
  exact he

private theorem log_half_at_820 {n : ℕ} (hn : 820 ≤ n) :
    Real.log ((n : ℝ)/2) ≤ 51/10+(n : ℝ)/820 := by
  have hnR : (820 : ℝ) ≤ n := by exact_mod_cast hn
  rw [show (n : ℝ)/2=410*((n : ℝ)/820) by ring,
    Real.log_mul (by norm_num) (ne_of_gt (by positivity))]
  linarith only [log_410_le_six_point_one,Real.log_le_sub_one_of_pos (show 0 < (n : ℝ)/820 by positivity)]

theorem family_14_8_scalar_at_820 {n : ℕ} (hn : 820 ≤ n) :
    n-1+84+genuineStockAtLeast n 8+
      (2*(n-2).choose 2+5*(n-1)+7*n-2*oneLineStockNine n)/6 ≤ n.choose 2+1 := by
  let Q := (2*(n-2).choose 2+5*(n-1)+7*n-2*oneLineStockNine n)/6
  have hsave : (genuineStockAtLeast n 8 : ℝ)+5*n ≤ genuineStock n := by
    exact_mod_cast genuine_stock_nine_saving hn
  have hstock := genuine_stock_log_bound (show 3 ≤ n by omega)
  have hQ : 12*(Q : ℝ) ≤ (n : ℝ)^2+12*n+156 := by
    exact_mod_cast crooked_quotient_upper hn
  have hnR : (820 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog := log_half_at_820 hn
  have hm := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ n by positivity)
  have hquad := mul_nonneg (show (0 : ℝ) ≤ n by positivity)
    (show 0 ≤ (n : ℝ)-820 by linarith)
  have hs : 2*((n : ℝ)-1+84+genuineStockAtLeast n 8+Q) ≤ (n : ℝ)*((n : ℝ)-1)+2 := by
    nlinarith only [hsave,hstock,hQ,hm,hquad,hnR]
  have hsub : (↑(n-1 : ℕ) : ℝ) = (n : ℝ)-1 := by
    simpa only [Nat.cast_one] using (Nat.cast_sub (show 1 ≤ n by omega) :
      (↑(n-1 : ℕ) : ℝ) = ↑n - ↑(1 : ℕ))
  rw [← hsub] at hs
  have hNat : 2*(n-1+84+genuineStockAtLeast n 8+Q) ≤ n*(n-1)+2 := by exact_mod_cast hs
  change n-1+84+genuineStockAtLeast n 8+Q ≤ _
  rw [Nat.choose_two_right]
  omega

theorem large_exclusive_no_counterexample_at_820 {n u v : ℕ}
    {F : Finset (Finset ℕ)} {B C : Finset ℕ} (hn : 820 ≤ n) (hF : Admissible n F)
    (huv : u < v) (hu : u ∈ Icc 1 n) (hv : v ∈ Icc 1 n) (hgap : FixedPairGap (v-u))
    (hcover : ∀ A ∈ F, u ∈ A ∨ v ∈ A)
    (hminU : ∀ A ∈ F, u ∉ A → 9 ≤ A.card)
    (hminV : ∀ A ∈ F, v ∉ A → 9 ≤ A.card)
    (hB : B ∈ F) (hBu : u ∉ B) (hC : C ∈ F) (hCv : v ∉ C)
    (hBGap : ∀ z ∈ B.erase v, FixedPairGap (max u z - min u z))
    (hCGap : ∀ z ∈ C.erase u, FixedPairGap (max v z - min v z))
    (hsmall : 12*((B.card-1)+(C.card-1)) ≤ n) :
    F.card ≤ n.choose 2+1 :=
  (large_exclusive_family_14_8_of_small_omitters hn hF huv hu hv hgap hcover hminU hminV
    hB hBu hC hCv hBGap hCGap hsmall).trans (family_14_8_scalar_at_820 hn)

#print axioms family_14_8_scalar_at_820
#print axioms large_exclusive_no_counterexample_at_820

private theorem log_820_le_seven : Real.log (820 : ℝ) ≤ 7 := by
  have h : (820 : ℚ) ≤ ∑ i ∈ range 27, (7 : ℚ)^i/i.factorial := by decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hr
  have he := hr.trans (Real.sum_le_exp_of_nonneg (x := 7) (by norm_num) 27)
  rwa [← Real.exp_log (by norm_num : (0 : ℝ) < 820),Real.exp_le_exp] at he

private theorem exception_slots_at_820 {n c : ℕ} (hn : 820 ≤ n) (hc : c ∈ Icc 1 n) :
    ((exceptionSlots n c n).card : ℝ) ≤ (n : ℝ)^2/46 := by
  classical
  let z := Real.sqrt ((n : ℝ)/820)
  have hnR : (820 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 ≤ (n : ℝ) := by positivity
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hz1 : 1 ≤ z := by
    have h : (1 : ℝ) ≤ (n : ℝ)/820 := by linarith
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h
  have hz2 : z^2 = (n : ℝ)/820 := Real.sq_sqrt (by positivity)
  have hzz : z ≤ z^2 := by
    have hm := mul_le_mul_of_nonneg_right hz1 hz0
    simpa only [one_mul,pow_two] using hm
  have hlog : Real.log (n : ℝ) ≤ 7*z := by
    have harg : 0 < (n : ℝ)/820 := by positivity
    have hs := Real.log_le_sub_one_of_pos (show 0 < z by linarith)
    change Real.log (Real.sqrt ((n : ℝ)/820)) ≤ z-1 at hs
    rw [Real.log_sqrt harg.le] at hs
    rw [show (n : ℝ) = 820*((n : ℝ)/820) by ring,Real.log_mul (by norm_num) harg.ne']
    linarith only [hs,log_820_le_seven,hz1]
  have hH := harmonic_le_one_add_log n
  have hd : ((divisibleExceptionSlots n c).card : ℝ) ≤ 14*(n : ℝ)*z^2 := by
    have h := divisible_exception_slots_bound hc
    push_cast at h
    have hh : (harmonic n : ℝ)-1 ≤ 7*z^2 := by linarith only [hH,hlog,hzz]
    exact h.trans ((mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*(n : ℝ) by positivity)).trans_eq (by ring))
  let P := ∑ p ∈ primeSteps n, (1 : ℝ)/(p : ℝ)
  have hp0 : 0 ≤ P := by dsimp [P]; positivity
  have hp := prime_reciprocal_log_bound (show 120 ≤ n by omega)
  have hP : P ≤ (403/150)*z := by
    change P ≤ 82/100+(4/15)*Real.log (n : ℝ) at hp
    linarith only [hp,hlog,hz1]
  have hP2 : P^2 ≤ (403/150 : ℝ)^2*z^2 :=
    (pow_le_pow_left₀ hp0 hP 2).trans_eq (by ring)
  have hprime := prime_exception_slots_bound (t := n) hc
  change ((primeExceptionSlots n c n).card : ℝ) ≤ (n : ℝ)/2*P^2 at hprime
  have hpr := hprime.trans (mul_le_mul_of_nonneg_left hP2 (show 0 ≤ (n : ℝ)/2 by positivity))
  have hE : ((exceptionSlots n c n).card : ℝ) ≤
      (divisibleExceptionSlots n c).card+(primeExceptionSlots n c n).card := by
    exact_mod_cast card_union_le (divisibleExceptionSlots n c) (primeExceptionSlots n c n)
  rw [hz2] at hd hpr
  nlinarith only [hE,hd,hpr,sq_nonneg (n : ℝ)]

private theorem crooked_rows_hit_budget_at_820 {n c : ℕ} {F S : Finset (Finset ℕ)}
    {B : Finset ℕ} (hn : 820 ≤ n) (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hS : S ⊆ rootedMembers (crookedMembers F) c) (hBc : c ∉ B)
    (hB : ∀ A ∈ S, (A ∩ B).Nonempty) :
    (S.card : ℝ) ≤ (B.card : ℝ)*n+(n : ℝ)^2/46 := by
  classical
  let G := S.filter (fun A => hittingDefect A B c)
  let E := S \ G
  have hGS : G ⊆ S := filter_subset _ _
  have hES : E ⊆ S := sdiff_subset
  have hground A (hA : A ∈ S) : A ⊆ Icc 1 n :=
    fun x hx => mem_Icc.mpr (hF.1.1.1 A (mem_filter.mp (mem_filter.mp (hS hA)).1).1 x hx)
  have hE : E.card ≤ (exceptionSlots n c n).card := by
    have hex A : ∃ x y, A ∈ E →
        RootPairDefect A c x y ∧ ExceptionalPairShape n c n {x,y} := by
      by_cases hA : A ∈ E
      · obtain ⟨b,hb⟩ := hB A (hES hA)
        obtain ⟨hbA,hbB⟩ := mem_inter.mp hb
        obtain ⟨hcrook,hcA⟩ := mem_filter.mp (hS (hES hA))
        have hno : ¬ hittingDefect A {b} c := by
          rintro ⟨x,y,z,hdef,hcT,w,hw⟩
          obtain ⟨hwT,hwB⟩ := mem_inter.mp hw
          have hbad : hittingDefect A B c :=
            ⟨x,y,z,hdef,hcT,w,mem_inter.mpr ⟨hwT,(mem_singleton.mp hwB).symm ▸ hbB⟩⟩
          exact (mem_sdiff.mp hA).2 (mem_filter.mpr ⟨hES hA,hbad⟩)
        have hbrd := hground A (hES hA)
        have hsize : A.card ≤ n := by
          simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card hbrd
        obtain ⟨x,y,hdef,hshape⟩ := exception_owner_has_shape hbrd (mem_filter.mp hcrook).2
          hcA hbA (fun he => hBc (he ▸ hbB)) hsize hno
        exact ⟨x,y,fun _ => ⟨hdef,hshape⟩⟩
      · exact ⟨0,0,fun h => (hA h).elim⟩
    choose x y hxy using hex
    apply card_le_card_of_injOn (fun A => ({x A,y A} : Finset ℕ))
    · intro A hA
      exact exceptional_shape_mem_slots hc (hxy A hA).2
    · intro A hA D hD he
      apply root_pair_defect_private hF.1.1
        (mem_filter.mp (mem_filter.mp (hS (hES hA))).1).1
        (mem_filter.mp (mem_filter.mp (hS (hES hD))).1).1 (hxy A hA).1
      change ({x A,y A} : Finset ℕ) = {x D,y D} at he
      rw [he]
      exact root_pair_defect_subset (hxy D hD).1
  have hG : G.card ≤ B.card*n := by
    obtain ⟨Z,hZG,hsmall,pair,hpair,hinj⟩ :=
      subfamily_rooted_hitting_catalogue (e := 0) hF hBc (hGS.trans hS)
        ⟨∅,by simp,fun _ hA _ => (mem_filter.mp hA).2⟩
    have hGC : G.card ≤ Z.card := by
      have := card_sdiff_add_card_eq_card hZG
      omega
    let T := (B ×ˢ Icc 1 n).image (fun p => ({p.1,p.2} : Finset ℕ))
    have hZ : Z.card ≤ T.card := by
      apply card_le_card_of_injOn pair ?_ hinj
      intro A hA
      obtain ⟨hp,⟨b,hb⟩,_⟩ := hpair A hA
      obtain ⟨hbP,hbB⟩ := mem_inter.mp hb
      obtain ⟨hs,hcard⟩ := mem_powersetCard.mp hp
      obtain ⟨x,y,_,he⟩ := card_eq_two.mp hcard
      have hgroundP : pair A ⊆ Icc 1 n := fun z hz => (mem_erase.mp (hs hz)).2
      rw [he] at hbP
      rcases mem_insert.mp hbP with rfl | hbP
      · exact mem_image.mpr ⟨(b,y),mem_product.mpr ⟨hbB,hgroundP (he.symm ▸ by simp)⟩,he.symm⟩
      · obtain rfl := mem_singleton.mp hbP
        exact mem_image.mpr ⟨(b,x),mem_product.mpr ⟨hbB,hgroundP (he.symm ▸ by simp)⟩,
          (pair_comm _ _).trans he.symm⟩
    have hT := card_image_le (s := B ×ˢ Icc 1 n) (f := fun p => ({p.1,p.2} : Finset ℕ))
    rw [card_product,Nat.card_Icc,Nat.add_sub_cancel] at hT
    exact hGC.trans (hZ.trans hT)
  have htotal : E.card+G.card = S.card := card_sdiff_add_card_eq_card hGS
  have htotalR : (S.card : ℝ) ≤ (B.card : ℝ)*n+(exceptionSlots n c n).card := by
    exact_mod_cast (show S.card ≤ B.card*n+(exceptionSlots n c n).card by omega)
  exact htotalR.trans (add_le_add_left (exception_slots_at_820 hn hc) _)

private theorem admissible_members_meet {n : ℕ} {F : Finset (Finset ℕ)}
    {A B : Finset ℕ} (hF : Admissible n F) (hA : A ∈ F) (hB : B ∈ F) :
    (A ∩ B).Nonempty := by
  by_cases he : A = B
  · subst B
    rw [inter_self]
    exact nonempty_iff_ne_empty.mpr (hF.1.2 A hA)
  · exact nonempty_iff_ne_empty.mpr (nonemptyAP_ne_empty (hF.1.1.2 A hA B hB he))

private theorem short_family_contact_bound {n : ℕ} {F S : Finset (Finset ℕ)} {W : Finset ℕ}
    (hF : Admissible n F) (hSF : S ⊆ F)
    (hcover : ∀ A ∈ S, (A ∩ W).Nonempty) (hsize : ∀ A ∈ S, A.card < 3) :
    S.card ≤ W.card*n := by
  let T := (W ×ˢ Icc 1 n).image (fun p => ({p.1,p.2} : Finset ℕ))
  have ht : S ⊆ T := by
    intro A hA
    have hc : A.card = 2 := by
      have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr (hF.1.2 A (hSF hA)))
      apply Classical.byContradiction
      intro hne
      obtain ⟨c,rfl⟩ := card_eq_one.mp (show A.card = 1 by have := hsize A hA; omega)
      obtain ⟨D,hD,hd⟩ := hF.2 c
      obtain ⟨p,hp⟩ := admissible_members_meet hF (hSF hA) hD
      exact hd ((mem_singleton.mp (mem_inter.mp hp).1) ▸ (mem_inter.mp hp).2)
    obtain ⟨x,y,_,he⟩ := card_eq_two.mp hc
    have hg : A ⊆ Icc 1 n := fun p hp => mem_Icc.mpr (hF.1.1.1 A (hSF hA) p hp)
    obtain ⟨c,hc⟩ := hcover A hA
    obtain ⟨hcA,hcT⟩ := mem_inter.mp hc
    rw [he] at hcA
    rcases mem_insert.mp hcA with rfl | hcA
    · exact mem_image.mpr ⟨(c,y),mem_product.mpr ⟨hcT,hg (he.symm ▸ by simp)⟩,he.symm⟩
    · obtain rfl := mem_singleton.mp hcA
      exact mem_image.mpr ⟨(c,x),mem_product.mpr ⟨hcT,hg (he.symm ▸ by simp)⟩,
        (pair_comm _ _).trans he.symm⟩
  have hT := card_image_le (s := W ×ˢ Icc 1 n)
    (f := fun p => ({p.1,p.2} : Finset ℕ))
  rw [card_product,Nat.card_Icc,Nat.add_sub_cancel] at hT
  exact (card_le_card ht).trans hT

/-- The two-point exclusion for small opposite omitters, without gap or minimum
row-size assumptions. The entire class at the first anchor uses one exception catalogue. -/
theorem two_point_small_omitters_no_counterexample_at_820 {n u v : ℕ}
    {F : Finset (Finset ℕ)} {B C : Finset ℕ} (hn : 820 ≤ n) (hF : Admissible n F)
    (hu : u ∈ Icc 1 n) (hv : v ∈ Icc 1 n) (hcover : ∀ A ∈ F, u ∈ A ∨ v ∈ A)
    (hB : B ∈ F) (hBu : u ∉ B) (hC : C ∈ F) (hCv : v ∉ C)
    (hsmall : 30*((B.card-1)+(C.card-1)) ≤ n) :
    F.card ≤ n.choose 2+1 := by
  classical
  let K := crookedMembers F
  let X := rootedMembers K u
  let Y := K \ X
  let P := (F \ K).filter (fun A => 3 ≤ A.card)
  let J := (F \ K).filter (fun A => ¬ 3 ≤ A.card)
  have hXF : X ⊆ F := (filter_subset _ _).trans (filter_subset _ _)
  have hYF : Y ⊆ F := sdiff_subset.trans (filter_subset _ _)
  have hX := crooked_rows_hit_budget_at_820 hn hF hu (S := X) (B := B) (fun _ h => h) hBu
    (fun A hA => admissible_members_meet hF (hXF hA) hB)
  have hxA A (hA : A ∈ Y) : u ∉ A :=
    fun h => (mem_sdiff.mp hA).2 (mem_filter.mpr ⟨(mem_sdiff.mp hA).1,h⟩)
  have hY : (Y.card : ℝ) ≤ ((C.erase u).card : ℝ)*n+(n : ℝ)^2/46 := by
    refine crooked_rows_hit_budget_at_820 hn hF hv (S := Y) (B := C.erase u) ?_
      (fun h => hCv (mem_erase.mp h).2) ?_
    · intro A hA
      exact mem_filter.mpr ⟨(mem_sdiff.mp hA).1,(hcover A (hYF hA)).resolve_left (hxA A hA)⟩
    · intro A hA
      obtain ⟨z,hz⟩ := admissible_members_meet hF (hYF hA) hC
      obtain ⟨hzA,hzC⟩ := mem_inter.mp hz
      exact ⟨z,mem_inter.mpr ⟨hzA,mem_erase.mpr ⟨fun e => hxA A hA (e ▸ hzA),hzC⟩⟩⟩
  have hP : P.card ≤ genuineStock n := by
    apply genuine_ap_stock_bound hF ((filter_subset _ _).trans sdiff_subset)
    intro A hA
    obtain ⟨hAK,hcard⟩ := mem_filter.mp hA
    exact ⟨hcard,Classical.byContradiction (fun he =>
      (mem_sdiff.mp hAK).2 (mem_filter.mpr ⟨(mem_sdiff.mp hAK).1,he⟩))⟩
  have hJ : J.card ≤ 2*n := by
    refine (short_family_contact_bound hF ((filter_subset _ _).trans sdiff_subset)
      (W := {u,v}) ?_ (fun _ hA => Nat.lt_of_not_ge (mem_filter.mp hA).2)).trans
        (Nat.mul_le_mul_right _ card_le_two)
    intro A hA
    rcases hcover A ((mem_sdiff.mp (mem_filter.mp hA).1).1) with h | h
    · exact ⟨u,mem_inter.mpr ⟨h,by simp⟩⟩
    · exact ⟨v,mem_inter.mpr ⟨h,by simp⟩⟩
  have hsplit₁ : Y.card+X.card = K.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have hsplit₂ : P.card+J.card = (F \ K).card := filter_card_add_filter_neg_card_eq_card _
  have hsplit₃ := card_sdiff_add_card_eq_card (filter_subset (s := F) (fun A => ¬NonemptyAP A))
  have hcount : F.card = X.card+Y.card+P.card+J.card := by change (F \ K).card+K.card=F.card at hsplit₃; omega
  have huC : u ∈ C := (hcover C hC).resolve_right hCv
  have hvB : v ∈ B := (hcover B hB).resolve_left hBu
  have hB1 : 1 ≤ B.card := card_pos.mpr ⟨v,hvB⟩
  have hC1 : 1 ≤ C.card := card_pos.mpr ⟨u,huC⟩
  have hBC : 30*(B.card+(C.erase u).card-1) ≤ n := by
    rw [card_erase_of_mem huC]
    omega
  have hBC' : 30*(B.card+(C.erase u).card) ≤ n+30 := by omega
  have hBCR : 30*((B.card : ℝ)+(C.erase u).card) ≤ (n : ℝ)+30 := by exact_mod_cast hBC'
  have hm := mul_le_mul_of_nonneg_right hBCR (show (0 : ℝ) ≤ n by positivity)
  have hPR : (P.card : ℝ) ≤ genuineStock n := by exact_mod_cast hP
  have hJR : (J.card : ℝ) ≤ 2*n := by exact_mod_cast hJ
  have hFR : (F.card : ℝ) = (X.card : ℝ)+Y.card+P.card+J.card := by exact_mod_cast hcount
  have hstock := genuine_stock_log_bound (show 3 ≤ n by omega)
  have hnR : (820 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog := log_half_at_820 hn
  have hlogN := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ n by positivity)
  have hquad := mul_nonneg (show (0 : ℝ) ≤ n by positivity)
    (show 0 ≤ (n : ℝ)-820 by linarith)
  have hR : 2*(F.card : ℝ) ≤ (n : ℝ)*((n : ℝ)-1)+2 := by
    nlinarith only [hX,hY,hm,hPR,hJR,hFR,hstock,hlogN,hquad,hnR]
  have hsub : (↑(n-1 : ℕ) : ℝ) = (n : ℝ)-1 := by
    simpa only [Nat.cast_one] using (Nat.cast_sub (show 1 ≤ n by omega) :
      (↑(n-1 : ℕ) : ℝ) = ↑n - ↑(1 : ℕ))
  rw [← hsub] at hR
  have hNat : 2*F.card ≤ n*(n-1)+2 := by exact_mod_cast hR
  rw [Nat.choose_two_right]
  omega

/-- A transversal of at most three points with a short omitter at each point
excludes a counterexample at every order at least 820. -/
theorem three_point_transversal_with_short_omitters_at_820 {n : ℕ}
    {F : Finset (Finset ℕ)} {W : Finset ℕ} (hn : 820 ≤ n) (hF : Admissible n F)
    (hWU : W ⊆ Icc 1 n) (hw : W.card ≤ 3) (hmeet : ∀ A ∈ F, (A ∩ W).Nonempty)
    (havoid : ∀ c ∈ W, ∃ B ∈ F, B.card ≤ 3 ∧ c ∉ B) :
    F.card ≤ n.choose 2+1 := by
  classical
  let K := crookedMembers F
  let P := (F \ K).filter (fun A => 3 ≤ A.card)
  let J := (F \ K).filter (fun A => ¬ 3 ≤ A.card)
  let R := fun c => rootedMembers K c
  have hcover : K ⊆ W.biUnion R := by
    intro A hA
    obtain ⟨c,hc⟩ := hmeet A (mem_filter.mp hA).1
    obtain ⟨hcA,hcW⟩ := mem_inter.mp hc
    exact mem_biUnion.mpr ⟨c,hcW,mem_filter.mpr ⟨hA,hcA⟩⟩
  have hbudget c (hc : c ∈ W) : ((R c).card : ℝ) ≤ 3*n+(n : ℝ)^2/46 := by
    obtain ⟨B,hB,hsize,hmiss⟩ := havoid c hc
    have hh := crooked_rows_hit_budget_at_820 hn hF (hWU hc)
      (S := R c) (B := B) (fun _ h => h) hmiss (fun A hA =>
        admissible_members_meet hF (mem_filter.mp (mem_filter.mp hA).1).1 hB)
    have hR : (B.card : ℝ) ≤ 3 := by exact_mod_cast hsize
    exact hh.trans (add_le_add_right (mul_le_mul_of_nonneg_right hR (by positivity)) _)
  have hK : (K.card : ℝ) ≤ 9*n+3*(n : ℝ)^2/46 := by
    have hc : K.card ≤ ∑ c ∈ W, (R c).card :=
      (card_le_card hcover).trans card_biUnion_le
    have hcR : (K.card : ℝ) ≤ ∑ c ∈ W, ((R c).card : ℝ) := by exact_mod_cast hc
    have hWR : (W.card : ℝ) ≤ 3 := by exact_mod_cast hw
    calc
      _ ≤ ∑ _ ∈ W, (3*n+(n : ℝ)^2/46) := hcR.trans (sum_le_sum hbudget)
      _ ≤ 3*(3*n+(n : ℝ)^2/46) := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hWR (by positivity)
      _ = _ := by ring
  have hP : P.card ≤ genuineStock n := by
    apply genuine_ap_stock_bound hF ((filter_subset _ _).trans sdiff_subset)
    intro A hA
    obtain ⟨hAK,hcard⟩ := mem_filter.mp hA
    exact ⟨hcard,Classical.byContradiction (fun he =>
      (mem_sdiff.mp hAK).2 (mem_filter.mpr ⟨(mem_sdiff.mp hAK).1,he⟩))⟩
  have hJ := short_family_contact_bound hF (S := J) (W := W)
    ((filter_subset _ _).trans sdiff_subset)
    (fun A hA => hmeet A ((mem_sdiff.mp (mem_filter.mp hA).1).1))
    (fun _ hA => Nat.lt_of_not_ge (mem_filter.mp hA).2)
  have hsplit₁ : P.card+J.card = (F \ K).card := filter_card_add_filter_neg_card_eq_card _
  have hsplit₂ := card_sdiff_add_card_eq_card (filter_subset (s := F) (fun A => ¬NonemptyAP A))
  have hcount : F.card = K.card+P.card+J.card := by
    change (F \ K).card+K.card=F.card at hsplit₂
    omega
  have hPR : (P.card : ℝ) ≤ genuineStock n := by exact_mod_cast hP
  have hJR : (J.card : ℝ) ≤ 3*n := by exact_mod_cast hJ.trans (Nat.mul_le_mul_right n hw)
  have hFR : (F.card : ℝ) = (K.card : ℝ)+P.card+J.card := by exact_mod_cast hcount
  have hstock := genuine_stock_log_bound (show 3 ≤ n by omega)
  have hnR : (820 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogN := mul_le_mul_of_nonneg_left (log_half_at_820 hn) (show (0 : ℝ) ≤ n by positivity)
  have hquad := mul_nonneg (show (0 : ℝ) ≤ n by positivity)
    (show 0 ≤ (n : ℝ)-820 by linarith)
  have hR : 2*(F.card : ℝ) ≤ (n : ℝ)*((n : ℝ)-1)+2 := by
    nlinarith only [hK,hPR,hJR,hFR,hstock,hlogN,hquad,hnR]
  have hsub : (↑(n-1 : ℕ) : ℝ) = (n : ℝ)-1 := by
    simpa only [Nat.cast_one] using (Nat.cast_sub (show 1 ≤ n by omega) :
      (↑(n-1 : ℕ) : ℝ) = ↑n - ↑(1 : ℕ))
  rw [← hsub] at hR
  have hNat : 2*F.card ≤ n*(n-1)+2 := by exact_mod_cast hR
  rw [Nat.choose_two_right]
  omega

theorem short_core_empty_at_three_no_counterexample_at_820 {n : ℕ}
    {F : Finset (Finset ℕ)} {W : Finset ℕ} (hn : 820 ≤ n) (hF : Admissible n F)
    (hW : W ∈ F) (hw : W.card ≤ 3)
    (havoid : ∀ c ∈ W, ∃ B ∈ F, B.card ≤ 3 ∧ c ∉ B) :
    F.card ≤ n.choose 2+1 :=
  three_point_transversal_with_short_omitters_at_820 hn hF
    (fun c hc => mem_Icc.mpr (hF.1.1.1 W hW c hc)) hw
    (fun _ hA => admissible_members_meet hF hA hW) havoid

theorem counterexample_short_core_three_nonempty {n : ℕ} {F : Finset (Finset ℕ)}
    (hn : 820 ≤ n) (hF : Admissible n F) (hlarge : n.choose 2+1 < F.card) :
    ∃ c ∈ Icc 1 n, ∀ A ∈ F, A.card ≤ 3 → c ∈ A := by
  apply Classical.byContradiction
  intro h
  have homit c (hc : c ∈ Icc 1 n) : ∃ B ∈ F, B.card ≤ 3 ∧ c ∉ B := by
    apply Classical.byContradiction
    intro hm
    apply h
    exact ⟨c,hc,fun A hA hs => Classical.byContradiction (fun hmiss => hm ⟨A,hA,hs,hmiss⟩)⟩
  obtain ⟨W,hW,hw,_⟩ := homit 1 (mem_Icc.mpr ⟨le_rfl,by omega⟩)
  exact (not_lt_of_ge (short_core_empty_at_three_no_counterexample_at_820 hn hF hW hw
    (fun c hc => homit c (mem_Icc.mpr (hF.1.1.1 W hW c hc))))) hlarge

#print axioms counterexample_short_core_three_nonempty
#print axioms three_point_transversal_with_short_omitters_at_820
#print axioms short_core_empty_at_three_no_counterexample_at_820
#print axioms two_point_small_omitters_no_counterexample_at_820

theorem no_sided_run_reserve_capacity_of_twelve_dvd {m : ℕ} (hm : 12 ∣ m)
    (free : Bool → Finset ℕ)
    (hchain : ∀ side b, b ∈ free side → ∀ c, c ∈ free side → b ∣ c ∨ c ∣ b)
    (hcap : ∀ b, b ∣ m → 1 < b → sidedRunSlotCapacity free b ≤ b.totient) : False := by
  have h4 := hcap 4 ((show 4 ∣ 12 by decide).trans hm) (by decide)
  have h6 := hcap 6 ((show 6 ∣ 12 by decide).trans hm) (by decide)
  rw [sidedRunSlotCapacity_eq,show (4 : ℕ).divisors.card = 3 by decide,
    show Nat.totient 4 = 2 by decide] at h4
  rw [sidedRunSlotCapacity_eq,show (6 : ℕ).divisors.card = 4 by decide,
    show Nat.totient 6 = 2 by decide] at h6
  have h6l : 6 ∈ free true := by
    by_contra h
    rw [if_neg h] at h6
    have hterm : 1 ≤ (if 6 ∈ free false then 0 else 1)+1 := by omega
    omega
  have h6r : 6 ∈ free false := by
    by_contra h
    rw [if_neg h] at h6
    have hterm : 1 ≤ 1+(if 6 ∈ free true then 0 else 1) := by omega
    omega
  have hne : ¬ (4 ∣ 6 ∨ 6 ∣ 4) := by decide
  have h4l : 4 ∉ free true := fun h => hne (hchain true 4 h 6 h6l)
  have h4r : 4 ∉ free false := fun h => hne (hchain false 4 h 6 h6r)
  rw [if_neg h4r,if_neg h4l] at h4
  omega

private def twoDefectRow : Finset ℕ := {1,3,4,5,6,7,8,9,10}

private instance (A : Finset ℕ) (x y z : ℕ) : Decidable (DefectiveTriple A x y z) := by
  unfold DefectiveTriple
  infer_instance

theorem two_defect_row_check :
    ∀ i ∈ Icc 1 10, ∀ j ∈ Icc 1 10,
      (DefectiveTriple twoDefectRow 7 i j ∨ DefectiveTriple twoDefectRow i 7 j ∨
        DefectiveTriple twoDefectRow i j 7) ↔ i = 1 ∧ (j = 6 ∨ j = 8) := by
  decide

theorem two_defect_row_in_large_exclusive_family :
    ∃ A ∈ (exclusiveCrookedRows {twoDefectRow,{1,11,12,13,14,15,16,17,18},{7,11}} 7 11),
      A = twoDefectRow ∧ A.card = 9 ∧
      Admissible 820 {twoDefectRow,{1,11,12,13,14,15,16,17,18},{7,11}} ∧
      (∀ D ∈ ({twoDefectRow,{1,11,12,13,14,15,16,17,18},{7,11}} : Finset (Finset ℕ)),
        (7 ∉ D ∨ 11 ∉ D) → 9 ≤ D.card) := by
  classical
  let B : Finset ℕ := {1,11,12,13,14,15,16,17,18}
  let C : Finset ℕ := {7,11}
  let F : Finset (Finset ℕ) := {twoDefectRow,B,C}
  change ∃ A ∈ exclusiveCrookedRows F 7 11, A = twoDefectRow ∧ A.card = 9 ∧
    Admissible 820 F ∧ (∀ D ∈ F, (7 ∉ D ∨ 11 ∉ D) → 9 ≤ D.card)
  have hdef : DefectiveTriple twoDefectRow 1 6 7 := by decide
  have hNA : ¬ NonemptyAP twoDefectRow := by
    intro h
    exact hdef.2.2.2.2.2 (tripleHull_subset_of_AP h hdef.2.2.1 hdef.2.2.2.1 hdef.2.2.2.2.1)
  refine ⟨twoDefectRow,mem_filter.mpr ⟨by decide,hNA,Or.inl (by decide),by decide⟩,rfl,
    by decide,?_,?_⟩
  · refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
    · intro D hD
      simp only [F,mem_insert,mem_singleton] at hD
      rcases hD with rfl | rfl | rfl <;> unfold InGround <;> decide
    · intro D hD E hE hne
      simp only [F,mem_insert,mem_singleton] at hD hE
      rcases hD with rfl | rfl | rfl <;> rcases hE with rfl | rfl | rfl
      all_goals first | exact (hne rfl).elim | apply nonemptyAP_of_card_le_two <;> decide
    · decide
    · intro x
      by_cases hx : x ∈ twoDefectRow
      · by_cases hB : x ∈ B
        · have hi : twoDefectRow ∩ B = {1} := by decide
          have hm : x ∈ ({1} : Finset ℕ) := hi ▸ mem_inter.mpr ⟨hx,hB⟩
          obtain rfl := mem_singleton.mp hm
          exact ⟨C,by decide,by decide⟩
        · exact ⟨B,by decide,hB⟩
      · exact ⟨twoDefectRow,by decide,hx⟩
  · decide

#print axioms two_defect_row_in_large_exclusive_family
#print axioms no_sided_run_reserve_capacity_of_twelve_dvd
#print axioms two_defect_row_check
#print axioms exclusive_crooked_bound_of_small_omitters
#print axioms fixed_pair_verified_gap_board_bound
#print axioms exclusive_crooked_ordered_contact_bound
#print axioms exclusive_crooked_contact_bound
#print axioms large_exclusive_family_split

end Erdos272.Nonstarred.Cutoff820
