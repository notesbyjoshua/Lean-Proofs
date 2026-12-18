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

private theorem log_820_le_twenty_seven_fourths : Real.log (820 : ℝ) ≤ 27/4 := by
  have h : (820 : ℚ) ≤ ∑ i ∈ range 27, (27/4 : ℚ)^i/i.factorial := by decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hr
  have he := hr.trans (Real.sum_le_exp_of_nonneg (x := 27/4) (by norm_num) 27)
  rwa [← Real.exp_log (by norm_num : (0 : ℝ) < 820),Real.exp_le_exp] at he

private theorem exception_slots_scaled {n c : ℕ} {base a : ℝ}
    (hn : 120 ≤ n) (hc : c ∈ Icc 1 n) (hbase : 0 < base)
    (hbn : base ≤ (n : ℝ)) (ha : 2 ≤ a) (hlogBase : Real.log base ≤ a) :
    ((exceptionSlots n c n).card : ℝ) ≤
      ((2*a+(82/100+(4/15)*a)^2/2)/base)*(n : ℝ)^2 := by
  classical
  let z := Real.sqrt ((n : ℝ)/base)
  have hn0 : 0 ≤ (n : ℝ) := by positivity
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hz1 : 1 ≤ z := by
    have h : (1 : ℝ) ≤ (n : ℝ)/base := (one_le_div hbase).2 hbn
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h
  have hz2 : z^2 = (n : ℝ)/base := Real.sq_sqrt (div_nonneg hn0 hbase.le)
  have hzz : z ≤ z^2 := by
    have hm := mul_le_mul_of_nonneg_right hz1 hz0
    simpa only [one_mul,pow_two] using hm
  have hlog : Real.log (n : ℝ) ≤ a*z := by
    have harg : 0 < (n : ℝ)/base := div_pos (hbase.trans_le hbn) hbase
    have hs := Real.log_le_sub_one_of_pos (show 0 < z by linarith)
    change Real.log (Real.sqrt ((n : ℝ)/base)) ≤ z-1 at hs
    rw [Real.log_sqrt harg.le] at hs
    rw [show (n : ℝ) = base*((n : ℝ)/base) by field_simp,Real.log_mul hbase.ne' harg.ne']
    nlinarith only [hs,hlogBase,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hz1)]
  have hH := harmonic_le_one_add_log n
  have hd : ((divisibleExceptionSlots n c).card : ℝ) ≤ (2*a)*(n : ℝ)*z^2 := by
    have h := divisible_exception_slots_bound hc
    push_cast at h
    have hlin := mul_le_mul_of_nonneg_left hzz (show 0 ≤ a by linarith)
    have hh : (harmonic n : ℝ)-1 ≤ a*z^2 := by linarith only [hH,hlog,hlin]
    exact h.trans ((mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*(n : ℝ) by positivity)).trans_eq (by ring))
  let P := ∑ p ∈ primeSteps n, (1 : ℝ)/(p : ℝ)
  have hp0 : 0 ≤ P := by dsimp [P]; positivity
  have hp := prime_reciprocal_log_bound hn
  have hP : P ≤ (82/100+(4/15)*a)*z := by
    change P ≤ 82/100+(4/15)*Real.log (n : ℝ) at hp
    nlinarith only [hp,hlog,hz1]
  have hP2 : P^2 ≤ (82/100+(4/15)*a)^2*z^2 :=
    (pow_le_pow_left₀ hp0 hP 2).trans_eq (by ring)
  have hprime := prime_exception_slots_bound (t := n) hc
  change ((primeExceptionSlots n c n).card : ℝ) ≤ (n : ℝ)/2*P^2 at hprime
  have hpr := hprime.trans (mul_le_mul_of_nonneg_left hP2 (show 0 ≤ (n : ℝ)/2 by positivity))
  have hE : ((exceptionSlots n c n).card : ℝ) ≤
      (divisibleExceptionSlots n c).card+(primeExceptionSlots n c n).card := by
    exact_mod_cast card_union_le (divisibleExceptionSlots n c) (primeExceptionSlots n c n)
  calc
    _ ≤ (2*a)*(n : ℝ)*z^2 + (n : ℝ)/2*((82/100+(4/15)*a)^2*z^2) :=
      hE.trans (add_le_add hd hpr)
    _ = _ := by rw [hz2]; ring

private theorem exception_slots_at_820 {n c : ℕ} (hn : 820 ≤ n) (hc : c ∈ Icc 1 n) :
    ((exceptionSlots n c n).card : ℝ) ≤ (n : ℝ)^2/48 := by
  have hb : (820 : ℝ) ≤ n := by exact_mod_cast hn
  have h := exception_slots_scaled (by omega) hc (by norm_num) hb (by norm_num)
    log_820_le_twenty_seven_fourths
  refine h.trans ?_
  rw [div_eq_mul_inv ((n : ℝ)^2), mul_comm ((n : ℝ)^2)]
  exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg (n : ℝ))

private theorem exception_slots_at_1350 {n c : ℕ} (hn : 1350 ≤ n) (hc : c ∈ Icc 1 n) :
    ((exceptionSlots n c n).card : ℝ) ≤ (n : ℝ)^2/73 := by
  have hb : (1350 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : Real.log (1350 : ℝ) ≤ 29/4 := by
    have h : (1350 : ℚ) ≤ ∑ i ∈ range 27, (29/4 : ℚ)^i/i.factorial := by decide +kernel
    have hr := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at hr
    have he := hr.trans (Real.sum_le_exp_of_nonneg (x := 29/4) (by norm_num) 27)
    rwa [← Real.exp_log (by norm_num : (0 : ℝ) < 1350),Real.exp_le_exp] at he
  have h := exception_slots_scaled (by omega) hc (by norm_num) hb (by norm_num) hlog
  refine h.trans ?_
  rw [div_eq_mul_inv ((n : ℝ)^2), mul_comm ((n : ℝ)^2)]
  exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg (n : ℝ))

private theorem crooked_rows_hit_budget_with_slots {n c : ℕ} {F S : Finset (Finset ℕ)}
    {B : Finset ℕ} (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hS : S ⊆ rootedMembers (crookedMembers F) c) (hBc : c ∉ B)
    (hB : ∀ A ∈ S, (A ∩ B).Nonempty) :
    S.card ≤ B.card*n+(exceptionSlots n c n).card := by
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
  omega

private theorem crooked_rows_hit_budget_48_at_820 {n c : ℕ} {F S : Finset (Finset ℕ)}
    {B : Finset ℕ} (hn : 820 ≤ n) (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hS : S ⊆ rootedMembers (crookedMembers F) c) (hBc : c ∉ B)
    (hB : ∀ A ∈ S, (A ∩ B).Nonempty) :
    (S.card : ℝ) ≤ (B.card : ℝ)*n+(n : ℝ)^2/48 := by
  have h : (S.card : ℝ) ≤ (B.card : ℝ)*n+(exceptionSlots n c n).card := by
    exact_mod_cast crooked_rows_hit_budget_with_slots hF hc hS hBc hB
  exact h.trans (add_le_add_left (exception_slots_at_820 hn hc) _)

private theorem crooked_rows_hit_budget_at_820 {n c : ℕ} {F S : Finset (Finset ℕ)}
    {B : Finset ℕ} (hn : 820 ≤ n) (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hS : S ⊆ rootedMembers (crookedMembers F) c) (hBc : c ∉ B)
    (hB : ∀ A ∈ S, (A ∩ B).Nonempty) :
    (S.card : ℝ) ≤ (B.card : ℝ)*n+(n : ℝ)^2/46 := by
  have h := crooked_rows_hit_budget_48_at_820 hn hF hc hS hBc hB
  nlinarith only [h,sq_nonneg (n : ℝ)]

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

/-- At most three transversal points suffice when their chosen omitters
have combined size at most eleven. -/
theorem three_point_transversal_with_small_total_omitters_at_820 {n : ℕ}
    {F : Finset (Finset ℕ)} {W : Finset ℕ} (hn : 820 ≤ n) (hF : Admissible n F)
    (hWU : W ⊆ Icc 1 n) (hw : W.card ≤ 3) (hmeet : ∀ A ∈ F, (A ∩ W).Nonempty)
    (B : ℕ → Finset ℕ) (havoid : ∀ c ∈ W, B c ∈ F ∧ c ∉ B c)
    (hBsum : (∑ c ∈ W, (B c).card) ≤ 11) :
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
  have hbudget c (hc : c ∈ W) : ((R c).card : ℝ) ≤ ((B c).card : ℝ)*n+(n : ℝ)^2/48 := by
    obtain ⟨hB,hmiss⟩ := havoid c hc
    exact crooked_rows_hit_budget_48_at_820 hn hF (hWU hc)
      (S := R c) (B := B c) (fun _ h => h) hmiss (fun A hA =>
        admissible_members_meet hF (mem_filter.mp (mem_filter.mp hA).1).1 hB)
  have hK : (K.card : ℝ) ≤ 11*n+3*(n : ℝ)^2/48 := by
    have hc : K.card ≤ ∑ c ∈ W, (R c).card :=
      (card_le_card hcover).trans card_biUnion_le
    have hcR : (K.card : ℝ) ≤ ∑ c ∈ W, ((R c).card : ℝ) := by exact_mod_cast hc
    have hWR : (W.card : ℝ) ≤ 3 := by exact_mod_cast hw
    have hBS : (∑ c ∈ W, ((B c).card : ℝ)) ≤ 11 := by exact_mod_cast hBsum
    have hs := hcR.trans (sum_le_sum hbudget)
    rw [sum_add_distrib,← sum_mul,sum_const,nsmul_eq_mul] at hs
    have hm := mul_le_mul_of_nonneg_right hBS (show (0 : ℝ) ≤ n by positivity)
    have hm' := mul_le_mul_of_nonneg_right hWR (show (0 : ℝ) ≤ (n : ℝ)^2/48 by positivity)
    linarith only [hs,hm,hm']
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

theorem three_point_transversal_with_short_omitters_at_820 {n : ℕ}
    {F : Finset (Finset ℕ)} {W : Finset ℕ} (hn : 820 ≤ n) (hF : Admissible n F)
    (hWU : W ⊆ Icc 1 n) (hw : W.card ≤ 3) (hmeet : ∀ A ∈ F, (A ∩ W).Nonempty)
    (havoid : ∀ c ∈ W, ∃ B ∈ F, B.card ≤ 3 ∧ c ∉ B) :
    F.card ≤ n.choose 2+1 := by
  classical
  have hx c : ∃ B : Finset ℕ, c ∈ W → B ∈ F ∧ B.card ≤ 3 ∧ c ∉ B := by
    by_cases h : c ∈ W
    · obtain ⟨B,hB⟩ := havoid c h
      exact ⟨B,fun _ => hB⟩
    · exact ⟨∅,fun hc => (h hc).elim⟩
  choose B hB using hx
  refine three_point_transversal_with_small_total_omitters_at_820 hn hF hWU hw hmeet B
    (fun c hc => ⟨(hB c hc).1,(hB c hc).2.2⟩) ?_
  calc
    _ ≤ ∑ _ ∈ W, (3 : ℕ) := sum_le_sum (fun c hc => (hB c hc).2.1)
    _ = W.card*3 := sum_const_nat (fun _ _ => rfl)
    _ ≤ 11 := by omega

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
#print axioms three_point_transversal_with_small_total_omitters_at_820
#print axioms three_point_transversal_with_short_omitters_at_820
#print axioms short_core_empty_at_three_no_counterexample_at_820
#print axioms two_point_small_omitters_no_counterexample_at_820

/-- Separate the short stock from genuine progressions of length at least three.
Any uniform loss in the latter is retained in the family bound. -/
theorem family_count_with_stock_loss {n loss : ℕ} {F : Finset (Finset ℕ)} {W : Finset ℕ}
    (hF : Admissible n F) (hmeet : ∀ A ∈ F, (A ∩ W).Nonempty)
    (hstock : ∀ S ⊆ F, (∀ A ∈ S, 3 ≤ A.card ∧ NonemptyAP A) →
      S.card+loss ≤ genuineStock n) :
    F.card+loss ≤ (crookedMembers F).card+genuineStock n+W.card*n := by
  classical
  let K := crookedMembers F
  let P := (F \ K).filter (fun A => 3 ≤ A.card)
  let J := (F \ K).filter (fun A => ¬ 3 ≤ A.card)
  have hP : P.card+loss ≤ genuineStock n := by
    apply hstock P ((filter_subset _ _).trans sdiff_subset)
    intro A hA
    obtain ⟨hAK,hcard⟩ := mem_filter.mp hA
    exact ⟨hcard,Classical.byContradiction (fun he =>
      (mem_sdiff.mp hAK).2 (mem_filter.mpr ⟨(mem_sdiff.mp hAK).1,he⟩))⟩
  have hJ := short_family_contact_bound hF (S := J) (W := W)
    ((filter_subset _ _).trans sdiff_subset)
    (fun A hA => hmeet A ((mem_sdiff.mp (mem_filter.mp hA).1).1))
    (fun _ hA => Nat.lt_of_not_ge (mem_filter.mp hA).2)
  have hsplit₁ : P.card+J.card = (F \ K).card := filter_card_add_filter_neg_card_eq_card _
  have hsplit₂ : (F \ K).card+K.card=F.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have hcount : F.card = K.card+P.card+J.card := by omega
  change F.card+loss ≤ K.card+genuineStock n+W.card*n
  omega

private theorem family_bound_of_crooked_envelope {n m : ℕ} {a b : ℝ}
    {F : Finset (Finset ℕ)} {W : Finset ℕ} (hm : 820 ≤ m) (hn : m ≤ n) (hF : Admissible n F)
    (ha : 0 ≤ a) (hmargin : a+86/10 ≤ (1/2-329/800-1/820-b)*(m : ℝ))
    (hw : W.card ≤ 3) (hmeet : ∀ A ∈ F, (A ∩ W).Nonempty)
    (hK : ((crookedMembers F).card : ℝ) ≤ a*n+b*(n : ℝ)^2) :
    F.card ≤ n.choose 2+1 := by
  have hcount := family_count_with_stock_loss (loss := 0) hF hmeet (by
    intro S hSF hS
    simpa using genuine_ap_stock_bound hF hSF hS)
  have hcountR : (F.card : ℝ) ≤
      ((crookedMembers F).card : ℝ)+genuineStock n+(W.card : ℝ)*n := by
    simp only [Nat.add_zero] at hcount
    exact_mod_cast hcount
  have hwR : (W.card : ℝ) ≤ 3 := by exact_mod_cast hw
  have hWn := mul_le_mul_of_nonneg_right hwR (show (0 : ℝ) ≤ n by positivity)
  have hstock := genuine_stock_log_bound (show 3 ≤ n by omega)
  have hmR : (820 : ℝ) ≤ m := by exact_mod_cast hm
  have hmnR : (m : ℝ) ≤ n := by exact_mod_cast hn
  have hlogN := mul_le_mul_of_nonneg_left (log_half_at_820 (hm.trans hn))
    (show (0 : ℝ) ≤ n by positivity)
  let δ : ℝ := 1/2-329/800-1/820-b
  change a+86/10 ≤ δ*(m : ℝ) at hmargin
  have hδ : 0 ≤ δ := by
    by_contra! hneg
    have hh := mul_neg_of_neg_of_pos hneg (show (0 : ℝ) < m by linarith)
    exact (not_lt_of_ge ((show 0 ≤ a+86/10 by positivity).trans hmargin)) hh
  have hmN := mul_le_mul_of_nonneg_right
    (hmargin.trans (mul_le_mul_of_nonneg_left hmnR hδ)) (show (0 : ℝ) ≤ n by positivity)
  dsimp [δ] at hmN
  have hR : 2*(F.card : ℝ) ≤ (n : ℝ)*((n : ℝ)-1)+2 := by
    nlinarith only [hK,hcountR,hWn,hstock,hlogN,hmN]
  have hsub : (↑(n-1 : ℕ) : ℝ) = (n : ℝ)-1 := by
    simpa only [Nat.cast_one] using (Nat.cast_sub (show 1 ≤ n by omega) :
      (↑(n-1 : ℕ) : ℝ) = ↑n - ↑(1 : ℕ))
  rw [← hsub] at hR
  have hNat : 2*F.card ≤ n*(n-1)+2 := by exact_mod_cast hR
  rw [Nat.choose_two_right]
  omega

private theorem family_bound_of_moderate_crooked_budget_at_820 {n : ℕ}
    {F : Finset (Finset ℕ)} {W : Finset ℕ} (hn : 820 ≤ n) (hF : Admissible n F)
    (hw : W.card ≤ 3) (hmeet : ∀ A ∈ F, (A ∩ W).Nonempty)
    (hK : ((crookedMembers F).card : ℝ) ≤ n+(3/40)*(n : ℝ)^2) :
    F.card ≤ n.choose 2+1 := by
  apply family_bound_of_crooked_envelope (m := 820) (a := 1) (b := 3/40)
    le_rfl hn hF (by norm_num) (by norm_num) hw hmeet
  simpa only [one_mul] using hK

private theorem family_bound_of_crooked_budget_at_820 {n : ℕ}
    {F : Finset (Finset ℕ)} {W : Finset ℕ} (hn : 820 ≤ n) (hF : Admissible n F)
    (hw : W.card ≤ 3) (hmeet : ∀ A ∈ F, (A ∩ W).Nonempty)
    (hK : ((crookedMembers F).card : ℝ) ≤ 4*n+(n : ℝ)^2/46) :
    F.card ≤ n.choose 2+1 := by
  apply family_bound_of_moderate_crooked_budget_at_820 hn hF hw hmeet
  have hnR : (820 : ℝ) ≤ n := by exact_mod_cast hn
  have hquad := mul_nonneg (show 0 ≤ (n : ℝ) by positivity)
    (show 0 ≤ (n : ℝ)-820 by linarith)
  nlinarith only [hK,hquad,hnR]

private theorem common_crooked_pair_budget {n u v : ℕ} {F S : Finset (Finset ℕ)}
    (hn : 820 ≤ n) (hF : Admissible n F) (hu : u ∈ Icc 1 n) (huv : u ≠ v)
    (hS : S ⊆ crookedMembers F) (hpair : ∀ A ∈ S, u ∈ A ∧ v ∈ A) :
    (S.card : ℝ) ≤ n+(n : ℝ)^2/46 := by
  have hh := crooked_rows_hit_budget_at_820 hn hF hu (S := S) (B := {v})
    (fun A hA => mem_filter.mpr ⟨hS hA,(hpair A hA).1⟩)
    (by simpa only [mem_singleton] using huv)
    (fun A hA => ⟨v,mem_inter.mpr ⟨(hpair A hA).2,mem_singleton_self _⟩⟩)
  simpa only [card_singleton,Nat.cast_one,one_mul] using hh

private theorem convex_exclusive_crooked_count {n u v : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F)
    (hconvex : ∀ A ∈ F, ∀ B ∈ F, u ∈ A → v ∉ A → u ∈ B → v ∉ B → A ≠ B →
      ∀ x ∈ A ∩ B, ∀ y ∈ A ∩ B, Icc x y ⊆ A ∩ B) :
    (exclusiveAt F u v).card ≤ n := by
  classical
  have h := shared_interval_witness_bound (a := u) (b := u) (U := Icc 1 n)
    (S := exclusiveAt F u v) le_rfl
    (fun A hA x hx => mem_Icc.mpr (hF.1.1.1 A (mem_filter.mp hA).1 x hx))
    (fun A hA x hx => by
      have he : x = u := by obtain ⟨hl,hr⟩ := mem_Icc.mp hx; omega
      rw [he]
      exact (mem_filter.mp hA).2.2.1)
    (fun A hA => (mem_filter.mp hA).2.1)
    (fun A hA B hB hne =>
      hconvex A (mem_filter.mp hA).1 B (mem_filter.mp hB).1
        (mem_filter.mp hA).2.2.1 (mem_filter.mp hA).2.2.2
        (mem_filter.mp hB).2.2.1 (mem_filter.mp hB).2.2.2 hne)
  exact h.trans (by simpa only [Nat.card_Icc,Nat.add_sub_cancel] using
    (card_le_card (sdiff_subset : (Icc 1 n \ Icc u u) ⊆ Icc 1 n)))

/-- When pairwise intersections of rows exclusive to either anchor are intervals,
the exclusive crooked counts are linear, independent of the omitter sizes. -/
theorem two_point_convex_exclusive_no_counterexample_at_820 {n u v : ℕ}
    {F : Finset (Finset ℕ)} (hn : 820 ≤ n) (hF : Admissible n F)
    (hu : u ∈ Icc 1 n) (huv : u ≠ v)
    (hcover : ∀ A ∈ F, u ∈ A ∨ v ∈ A)
    (hconvex : ∀ a b : ℕ, (a = u ∧ b = v) ∨ (a = v ∧ b = u) →
      ∀ A ∈ F, ∀ B ∈ F, a ∈ A → b ∉ A → a ∈ B → b ∉ B → A ≠ B →
        ∀ x ∈ A ∩ B, ∀ y ∈ A ∩ B, Icc x y ⊆ A ∩ B) :
    F.card ≤ n.choose 2+1 := by
  classical
  let K := crookedMembers F
  let C := K.filter (fun A => u ∈ A ∧ v ∈ A)
  let X := exclusiveAt F u v
  let Y := exclusiveAt F v u
  have hC := common_crooked_pair_budget hn hF hu huv
    (S := C) (filter_subset _ _) (fun A hA => (mem_filter.mp hA).2)
  have hX := convex_exclusive_crooked_count hF (hconvex u v (Or.inl ⟨rfl,rfl⟩))
  have hY := convex_exclusive_crooked_count hF (hconvex v u (Or.inr ⟨rfl,rfl⟩))
  have hsub : K ⊆ C ∪ X ∪ Y := by
    intro A hA
    obtain ⟨hAF,hNA⟩ := mem_filter.mp hA
    by_cases hx : u ∈ A
    · by_cases hy : v ∈ A
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hA,hx,hy⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hAF,hNA,hx,hy⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hAF,hNA,(hcover A hAF).resolve_left hx,hx⟩)
  have hsum := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have hsumR : (K.card : ℝ) ≤ (C.card : ℝ)+X.card+Y.card := by exact_mod_cast hsum
  have hXR : (X.card : ℝ) ≤ n := by exact_mod_cast hX
  have hYR : (Y.card : ℝ) ≤ n := by exact_mod_cast hY
  refine family_bound_of_crooked_budget_at_820 hn hF (W := {u,v}) (card_le_two.trans (by decide)) ?_ ?_
  · intro A hA
    rcases hcover A hA with h | h
    · exact ⟨u,mem_inter.mpr ⟨h,by simp⟩⟩
    · exact ⟨v,mem_inter.mpr ⟨h,by simp⟩⟩
  · change (K.card : ℝ) ≤ _
    linarith only [hsumR,hC,hXR,hYR]

/-- One convex exclusive class and one small witness suffice. The other
anchor's omitters have no size restriction. -/
theorem two_point_one_convex_exclusive_no_counterexample_at_820 {n u v : ℕ}
    {F : Finset (Finset ℕ)} {B : Finset ℕ} (hn : 820 ≤ n) (hF : Admissible n F)
    (hu : u ∈ Icc 1 n) (hcover : ∀ A ∈ F, u ∈ A ∨ v ∈ A)
    (hB : B ∈ F) (hBu : u ∉ B) (hsmall : 20*B.card ≤ n)
    (hconvex : ∀ A ∈ F, ∀ D ∈ F, v ∈ A → u ∉ A → v ∈ D → u ∉ D → A ≠ D →
      ∀ x ∈ A ∩ D, ∀ y ∈ A ∩ D, Icc x y ⊆ A ∩ D) :
    F.card ≤ n.choose 2+1 := by
  classical
  let K := crookedMembers F
  let X := rootedMembers K u
  let Y := exclusiveAt F v u
  have hXF : X ⊆ F := (filter_subset _ _).trans (filter_subset _ _)
  have hX := crooked_rows_hit_budget_48_at_820 hn hF hu (S := X) (B := B)
    (fun _ h => h) hBu (fun A hA => admissible_members_meet hF (hXF hA) hB)
  have hY := convex_exclusive_crooked_count hF hconvex
  have hY' : (Y.card : ℝ) ≤ n := by exact_mod_cast hY
  have hsub : K ⊆ X ∪ Y := by
    intro A hA
    obtain ⟨hAF,hNA⟩ := mem_filter.mp hA
    by_cases hx : u ∈ A
    · exact mem_union_left _ (mem_filter.mpr ⟨hA,hx⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hAF,hNA,(hcover A hAF).resolve_left hx,hx⟩)
  have hc : (K.card : ℝ) ≤ (X.card : ℝ)+Y.card := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have hBR : 20*(B.card : ℝ) ≤ n := by exact_mod_cast hsmall
  have hm := mul_le_mul_of_nonneg_right hBR (show (0 : ℝ) ≤ n by positivity)
  refine family_bound_of_moderate_crooked_budget_at_820 hn hF (W := {u,v})
    (card_le_two.trans (by decide)) ?_ ?_
  · intro A hA
    rcases hcover A hA with h | h
    · exact ⟨u,mem_inter.mpr ⟨h,by simp⟩⟩
    · exact ⟨v,mem_inter.mpr ⟨h,by simp⟩⟩
  · change (K.card : ℝ) ≤ _
    nlinarith only [hX,hY',hc,hm,sq_nonneg (n : ℝ)]

theorem large_avoiders_no_counterexample_at_820 {n c : ℕ}
    {F : Finset (Finset ℕ)} (hn : 820 ≤ n) (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hsize : ∀ A ∈ F, c ∉ A → n ≤ A.card+(3*n+2)/10) :
    F.card ≤ n.choose 2+1 := by
  exact nearStar_bound hF hc (h := (3*n+2)/10) (by omega) (by omega) hsize

/-- Long triple labels bound the rows avoiding both anchors. The two
single-anchor classes have a separate interval-intersection hypothesis. -/
theorem long_triple_labels_with_convex_exclusive_no_counterexample_at_820 {n u v : ℕ}
    {F : Finset (Finset ℕ)} {L : Finset ℕ} (hn : 820 ≤ n) (hF : Admissible n F)
    (hu : u ∈ Icc 1 n) (huv : u ≠ v) (hL : (n+1)/2 < L.card)
    (htriples : ∀ z ∈ L, ({u,v,z} : Finset ℕ) ∈ F)
    (hconvex : ∀ a b : ℕ, (a = u ∧ b = v) ∨ (a = v ∧ b = u) →
      ∀ A ∈ F, ∀ B ∈ F, a ∈ A → b ∉ A → a ∈ B → b ∉ B → A ≠ B →
        ∀ x ∈ A ∩ B, ∀ y ∈ A ∩ B, Icc x y ⊆ A ∩ B) :
    F.card ≤ n.choose 2+1 := by
  classical
  let K := crookedMembers F
  let C := K.filter (fun A => u ∈ A ∧ v ∈ A)
  let X := exclusiveAt F u v
  let Y := exclusiveAt F v u
  let Z := K.filter (fun A => u ∉ A ∧ v ∉ A)
  have hZF : Z ⊆ F := (filter_subset _ _).trans (filter_subset _ _)
  have hC := common_crooked_pair_budget hn hF hu huv
    (S := C) (filter_subset _ _) (fun A hA => (mem_filter.mp hA).2)
  have hX := convex_exclusive_crooked_count hF (hconvex u v (Or.inl ⟨rfl,rfl⟩))
  have hY := convex_exclusive_crooked_count hF (hconvex v u (Or.inr ⟨rfl,rfl⟩))
  have hZ : Z.card ≤ n := by
    refine (long_label_crooked_bound (U := Icc 1 n) hF hZF hL ?_).trans ?_
    · intro A hA
      obtain ⟨hAK,huA,hvA⟩ := mem_filter.mp hA
      refine ⟨?_,fun z hz => mem_Icc.mpr (hF.1.1.1 A (hZF hA) z hz),
        (mem_filter.mp hAK).2⟩
      intro z hz
      obtain ⟨w,hw⟩ := admissible_members_meet hF (hZF hA) (htriples z hz)
      obtain ⟨hwA,hwT⟩ := mem_inter.mp hw
      simp only [mem_insert,mem_singleton] at hwT
      rcases hwT with rfl | rfl | rfl
      · exact (huA hwA).elim
      · exact (hvA hwA).elim
      · exact hwA
    · simp only [Nat.card_Icc,Nat.add_sub_cancel]
      omega
  have hsub : K ⊆ C ∪ X ∪ Y ∪ Z := by
    intro A hA
    obtain ⟨hAF,hNA⟩ := mem_filter.mp hA
    by_cases hx : u ∈ A <;> by_cases hy : v ∈ A
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hA,hx,hy⟩)))
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hAF,hNA,hx,hy⟩)))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hAF,hNA,hy,hx⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hA,hx,hy⟩)
  have hsum := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _)) _))
  have hsumR : (K.card : ℝ) ≤ (C.card : ℝ)+X.card+Y.card+Z.card := by exact_mod_cast hsum
  have hXR : (X.card : ℝ) ≤ n := by exact_mod_cast hX
  have hYR : (Y.card : ℝ) ≤ n := by exact_mod_cast hY
  have hZR : (Z.card : ℝ) ≤ n := by exact_mod_cast hZ
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < L.card by omega)
  refine family_bound_of_crooked_budget_at_820 hn hF (W := {u,v,z}) ?_
    (fun A hA => admissible_members_meet hF hA (htriples z hz)) ?_
  · exact (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
  · change (K.card : ℝ) ≤ _
    linarith only [hsumR,hC,hXR,hYR,hZR]

theorem long_triple_labels_with_no_single_anchor_rows_at_820 {n u v : ℕ}
    {F : Finset (Finset ℕ)} {L : Finset ℕ} (hn : 820 ≤ n) (hF : Admissible n F)
    (hu : u ∈ Icc 1 n) (huv : u ≠ v) (hL : (n+1)/2 < L.card)
    (htriples : ∀ z ∈ L, ({u,v,z} : Finset ℕ) ∈ F)
    (hno : ∀ A ∈ F, u ∈ A ↔ v ∈ A) : F.card ≤ n.choose 2+1 := by
  apply long_triple_labels_with_convex_exclusive_no_counterexample_at_820
    hn hF hu huv hL htriples
  intro a b hAB A hA B hB ha hb haB hbB hne x hx y hy
  rcases hAB with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact (hb ((hno A hA).1 ha)).elim
  · exact (hb ((hno A hA).2 ha)).elim

#print axioms two_point_one_convex_exclusive_no_counterexample_at_820
#print axioms two_point_convex_exclusive_no_counterexample_at_820
#print axioms large_avoiders_no_counterexample_at_820
#print axioms long_triple_labels_with_convex_exclusive_no_counterexample_at_820
#print axioms long_triple_labels_with_no_single_anchor_rows_at_820

/-- A contact pair forces the absent anchor in any AP containing it
and the root. Such a pair has at most one owner among the exclusive rows. -/
def APForcesAnchor (root absent x y : ℕ) : Prop :=
  ∀ P : Finset ℕ, NonemptyAP P → root ∈ P → x ∈ P → y ∈ P → absent ∈ P

theorem ap_forces_anchor_of_ordered_triple_hull {u v x y : ℕ}
    (hv : v ∈ tripleHull x u y) : APForcesAnchor u v x y := by
  intro P hP hu hx hy
  exact tripleHull_subset_of_AP hP hx hu hy hv

private theorem crooked_rows_with_forced_cross_contacts_at_820 {n u v : ℕ}
    {F S : Finset (Finset ℕ)} {H : Finset ℕ} {Q : Finset (ℕ × ℕ)}
    (hn : 820 ≤ n) (hF : Admissible n F) (hu : u ∈ Icc 1 n)
    (hS : S ⊆ rootedMembers (crookedMembers F) u) (hHu : u ∉ H)
    (hforce : ∀ q ∈ Q, APForcesAnchor u v q.1 q.2)
    (hroute : ∀ A ∈ S, (A ∩ H).Nonempty ∨
      (v ∉ A ∧ ∃ q ∈ Q, q.1 ∈ A ∧ q.2 ∈ A)) :
    (S.card : ℝ) ≤ (H.card : ℝ)*n+(n : ℝ)^2/48+Q.card := by
  classical
  let X := S.filter (fun A => (A ∩ H).Nonempty)
  let Y := S \ X
  have hXS : X ⊆ S := filter_subset _ _
  have hYS : Y ⊆ S := sdiff_subset
  have hX := crooked_rows_hit_budget_48_at_820 hn hF hu (hXS.trans hS) hHu
    (fun A hA => (mem_filter.mp hA).2)
  have hd A (hA : A ∈ Y) : v ∉ A ∧ ∃ q ∈ Q, q.1 ∈ A ∧ q.2 ∈ A :=
    (hroute A (hYS hA)).resolve_left (fun h => (mem_sdiff.mp hA).2 (mem_filter.mpr ⟨hYS hA,h⟩))
  have hY : Y.card ≤ Q.card := by
    have hex A : ∃ q : ℕ × ℕ, A ∈ Y → q ∈ Q ∧ q.1 ∈ A ∧ q.2 ∈ A := by
      by_cases hA : A ∈ Y
      · obtain ⟨q,hq⟩ := (hd A hA).2
        exact ⟨q,fun _ => hq⟩
      · exact ⟨(0,0),fun h => (hA h).elim⟩
    choose q hq using hex
    apply card_le_card_of_injOn q
    · exact fun A hA => (hq A hA).1
    · intro A hA D hD he
      apply Classical.byContradiction
      intro hne
      obtain ⟨hAc,huA⟩ := mem_filter.mp (hS (hYS hA))
      obtain ⟨hDc,huD⟩ := mem_filter.mp (hS (hYS hD))
      have hAP := hF.1.1.2 A (mem_filter.mp hAc).1 D (mem_filter.mp hDc).1 hne
      have hqD := (hq D hD).2
      rw [← he] at hqD
      have hmem := hforce (q A) (hq A hA).1 _ hAP
        (mem_inter.mpr ⟨huA,huD⟩) (mem_inter.mpr ⟨(hq A hA).2.1,hqD.1⟩)
        (mem_inter.mpr ⟨(hq A hA).2.2,hqD.2⟩)
      exact (hd A hA).1 (mem_inter.mp hmem).1
  have hY' : (Y.card : ℝ) ≤ Q.card := by exact_mod_cast hY
  have hsplit : Y.card+X.card=S.card := card_sdiff_add_card_eq_card hXS
  have hsplit' : (Y.card : ℝ)+X.card=S.card := by exact_mod_cast hsplit
  linarith only [hX,hY',hsplit']

/-- The intersection of the two opposite omitters is a direct contact.
If a row misses it, it meets both differences. -/
theorem opposite_omitter_wings_route {n v : ℕ} {F : Finset (Finset ℕ)}
    {B D H A : Finset ℕ} {Q : Finset (ℕ × ℕ)} (hF : Admissible n F)
    (hA : A ∈ F) (hB : B ∈ F) (hD : D ∈ F) (hv : v ∉ A)
    (hI : (B ∩ D).erase v ⊆ H)
    (hwings : ∀ x ∈ B \ D, ∀ y ∈ D \ B, x ∈ H ∨ y ∈ H ∨ (x,y) ∈ Q) :
    (A ∩ H).Nonempty ∨ (v ∉ A ∧ ∃ q ∈ Q, q.1 ∈ A ∧ q.2 ∈ A) := by
  by_cases h : (A ∩ H).Nonempty
  · exact Or.inl h
  obtain ⟨x,hx⟩ := admissible_members_meet hF hA hB
  obtain ⟨y,hy⟩ := admissible_members_meet hF hA hD
  obtain ⟨hxA,hxB⟩ := mem_inter.mp hx
  obtain ⟨hyA,hyD⟩ := mem_inter.mp hy
  have hxD : x ∉ D := fun hxD =>
    h ⟨x,mem_inter.mpr ⟨hxA,hI (mem_erase.mpr ⟨fun he => hv (he ▸ hxA),mem_inter.mpr ⟨hxB,hxD⟩⟩)⟩⟩
  have hyB : y ∉ B := fun hyB =>
    h ⟨y,mem_inter.mpr ⟨hyA,hI (mem_erase.mpr ⟨fun he => hv (he ▸ hyA),mem_inter.mpr ⟨hyB,hyD⟩⟩)⟩⟩
  have hQ := (hwings x (mem_sdiff.mpr ⟨hxB,hxD⟩) y (mem_sdiff.mpr ⟨hyD,hyB⟩)).resolve_left
    (fun hxH => h ⟨x,mem_inter.mpr ⟨hxA,hxH⟩⟩)
  exact Or.inr ⟨hv,(x,y),hQ.resolve_left (fun hyH => h ⟨y,mem_inter.mpr ⟨hyA,hyH⟩⟩),hxA,hyA⟩

/-- Count crooked rows by their two exclusive contact budgets and the common anchor class. -/
theorem two_point_crooked_cross_bound_at_820 {n u v : ℕ}
    {F : Finset (Finset ℕ)} {H K : Finset ℕ} {Q R : Finset (ℕ × ℕ)}
    (hn : 820 ≤ n) (hF : Admissible n F) (hu : u ∈ Icc 1 n) (hv : v ∈ Icc 1 n)
    (hcover : ∀ A ∈ F, u ∈ A ∨ v ∈ A)
    (hHu : u ∉ H) (hvH : v ∈ H) (hKv : v ∉ K)
    (hQ : ∀ q ∈ Q, APForcesAnchor u v q.1 q.2) (hR : ∀ q ∈ R, APForcesAnchor v u q.1 q.2)
    (hX : ∀ A ∈ F, u ∈ A → v ∉ A → (A ∩ H).Nonempty ∨
      ∃ q ∈ Q, q.1 ∈ A ∧ q.2 ∈ A)
    (hY : ∀ A ∈ F, v ∈ A → u ∉ A → (A ∩ K).Nonempty ∨
      ∃ q ∈ R, q.1 ∈ A ∧ q.2 ∈ A)
    : ((crookedMembers F).card : ℝ) ≤
      ((H.card : ℝ)+K.card)*n+Q.card+R.card+(n : ℝ)^2/24 := by
  classical
  let C := crookedMembers F
  let X := rootedMembers C u
  let Y := C \ X
  have hXF : X ⊆ F := (filter_subset _ _).trans (filter_subset _ _)
  have hYF : Y ⊆ F := sdiff_subset.trans (filter_subset _ _)
  have hx := crooked_rows_with_forced_cross_contacts_at_820 hn hF hu (S := X)
    (fun _ h => h) hHu hQ (by
      intro A hA
      by_cases hvA : v ∈ A
      · exact Or.inl ⟨v,mem_inter.mpr ⟨hvA,hvH⟩⟩
      · rcases hX A (hXF hA) (mem_filter.mp hA).2 hvA with h | h
        · exact Or.inl h
        · exact Or.inr ⟨hvA,h⟩)
  have hnot A (hA : A ∈ Y) : u ∉ A := fun h =>
    (mem_sdiff.mp hA).2 (mem_filter.mpr ⟨(mem_sdiff.mp hA).1,h⟩)
  have hvA A (hA : A ∈ Y) : v ∈ A := (hcover A (hYF hA)).resolve_left (hnot A hA)
  have hy := crooked_rows_with_forced_cross_contacts_at_820 hn hF hv (S := Y)
    (fun A hA => mem_filter.mpr ⟨(mem_sdiff.mp hA).1,hvA A hA⟩) hKv hR (by
      intro A hA
      rcases hY A (hYF hA) (hvA A hA) (hnot A hA) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨hnot A hA,h⟩)
  have hC : (Y.card : ℝ)+X.card=C.card := by
    exact_mod_cast (show Y.card+X.card=C.card from card_sdiff_add_card_eq_card (filter_subset _ _))
  change (C.card : ℝ) ≤ _
  nlinarith only [hx,hy,hC]

/-- A two-point exclusion using forced cross contacts instead of convexity or
bounds on the sizes of the omitters. The contact condition is local to each anchor. -/
theorem two_point_forced_cross_contacts_at_820 {n u v : ℕ}
    {F : Finset (Finset ℕ)} {H K : Finset ℕ} {Q R : Finset (ℕ × ℕ)}
    (hn : 820 ≤ n) (hF : Admissible n F) (hu : u ∈ Icc 1 n) (hv : v ∈ Icc 1 n)
    (hcover : ∀ A ∈ F, u ∈ A ∨ v ∈ A)
    (hHu : u ∉ H) (hvH : v ∈ H) (hKv : v ∉ K)
    (hQ : ∀ q ∈ Q, APForcesAnchor u v q.1 q.2) (hR : ∀ q ∈ R, APForcesAnchor v u q.1 q.2)
    (hX : ∀ A ∈ F, u ∈ A → v ∉ A → (A ∩ H).Nonempty ∨
      ∃ q ∈ Q, q.1 ∈ A ∧ q.2 ∈ A)
    (hY : ∀ A ∈ F, v ∈ A → u ∉ A → (A ∩ K).Nonempty ∨
      ∃ q ∈ R, q.1 ∈ A ∧ q.2 ∈ A)
    (hbudget : 30*((H.card-1+K.card)*n+Q.card+R.card) ≤ n^2) :
    F.card ≤ n.choose 2+1 := by
  have hcrooked := two_point_crooked_cross_bound_at_820 hn hF hu hv hcover
    hHu hvH hKv hQ hR hX hY
  have hH : 1 ≤ H.card := card_pos.mpr ⟨v,hvH⟩
  have hcalc : (H.card-1+K.card)*n+Q.card+R.card+n=(H.card+K.card)*n+Q.card+R.card := by
    have he : H.card+K.card=H.card-1+K.card+1 := by omega
    rw [he]
    simp only [Nat.add_mul,Nat.one_mul]
    omega
  have hb' : 30*((H.card+K.card)*n+Q.card+R.card) ≤ n^2+30*n := by
    rw [← hcalc,Nat.mul_add]
    exact Nat.add_le_add_right hbudget _
  have hbR : 30*(((H.card : ℝ)+K.card)*n+Q.card+R.card) ≤ (n : ℝ)^2+30*n := by
    exact_mod_cast hb'
  refine family_bound_of_moderate_crooked_budget_at_820 hn hF (W := {u,v})
    (card_le_two.trans (by decide)) ?_ ?_
  · intro A hA
    rcases hcover A hA with h | h
    · exact ⟨u,mem_inter.mpr ⟨h,by simp⟩⟩
    · exact ⟨v,mem_inter.mpr ⟨h,by simp⟩⟩
  · nlinarith only [hcrooked,hbR,sq_nonneg (n : ℝ)]

#print axioms opposite_omitter_wings_route
#print axioms two_point_forced_cross_contacts_at_820

private theorem crooked_avoiders_of_checked_pairs {n : ℕ} {F S Q : Finset (Finset ℕ)}
    (hF : Admissible n F) (hS : S ⊆ crookedMembers F)
    (hpairs : ∀ T ∈ Q, T.card = 2 ∧
      ∀ x ∈ T, ∀ y ∈ T, x < y → FixedPairGap (y-x))
    (hcover : ∀ A ∈ S, ∃ T ∈ Q, T ⊆ A) :
    S.card ≤ Q.card*n := by
  classical
  let R := fun T => S.filter (fun A => T ⊆ A)
  have hR (T : Finset ℕ) (hT : T ∈ Q) : (R T).card ≤ n := by
    obtain ⟨hc,hgap⟩ := hpairs T hT
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hc
    have hlocal {x y : ℕ} (hxy : x < y) (hverified : FixedPairGap (y-x)) :
        (R {x,y}).card ≤ n := by
      by_cases hn : (R {x,y}).Nonempty
      · obtain ⟨A,hA⟩ := hn
        have hRF : R {x,y} ⊆ F := (filter_subset _ _).trans (hS.trans (filter_subset _ _))
        have hxA := (mem_filter.mp hA).2 (mem_insert_self _ _)
        have hyA := (mem_filter.mp hA).2 (by simp : y ∈ ({x,y} : Finset ℕ))
        have hground A (hA : A ∈ R {x,y}) : A ⊆ Icc 1 n :=
          fun z hz => mem_Icc.mpr (hF.1.1.1 A (hRF hA) z hz)
        have h := fixed_pair_verified_gap_board_bound hF hRF hxy hverified
          (hground A hA hxA) (hground A hA hyA) hground
          (fun D hD => ⟨(mem_filter.mp hD).2 (by simp : x ∈ ({x,y} : Finset ℕ)),
            (mem_filter.mp hD).2 (by simp : y ∈ ({x,y} : Finset ℕ))⟩)
          (fun D hD => (mem_filter.mp (hS (mem_filter.mp hD).1)).2)
        rw [Nat.card_Icc,Nat.add_sub_cancel] at h
        omega
      · simp [not_nonempty_iff_eq_empty.mp hn]
    rcases lt_or_gt_of_ne hab with hh | hh
    · exact hlocal hh (hgap a (by simp) b (by simp) hh)
    · rw [pair_comm]
      exact hlocal hh (hgap b (by simp) a (by simp) hh)
  have hsub : S ⊆ Q.biUnion R := by
    intro A hA
    obtain ⟨T,hT,hs⟩ := hcover A hA
    exact mem_biUnion.mpr ⟨T,hT,mem_filter.mpr ⟨hA,hs⟩⟩
  exact (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ hR)

private theorem rooted_short_core_pair_budget_at_820 {n c : ℕ}
    {F : Finset (Finset ℕ)} {W B : Finset ℕ} {Q : Finset (Finset ℕ)}
    (hn : 820 ≤ n) (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hWF : W ∈ F) (hW : W.card ≤ 3)
    (hBF : B ∈ F) (hcB : c ∉ B) (hB : 20*B.card ≤ n)
    (hQ : Q.card ≤ 4)
    (hpairs : ∀ T ∈ Q, T.card = 2 ∧
      ∀ x ∈ T, ∀ y ∈ T, x < y → FixedPairGap (y-x))
    (hcover : ∀ A ∈ F, c ∉ A → ∃ T ∈ Q, T ⊆ A) :
    F.card ≤ n.choose 2+1 := by
  classical
  let K := crookedMembers F
  let X := rootedMembers K c
  let Y := K \ X
  have hKS : K ⊆ F := filter_subset _ _
  have hXS : X ⊆ F := (filter_subset _ _).trans hKS
  have hYS : Y ⊆ K := sdiff_subset
  have hx := crooked_rows_hit_budget_48_at_820 hn hF hc (S := X)
    (fun _ h => h) hcB (fun A hA => admissible_members_meet hF (hXS hA) hBF)
  have hy := (crooked_avoiders_of_checked_pairs hF hYS hpairs
    (fun A hA => hcover A (hKS (hYS hA))
      (fun h => (mem_sdiff.mp hA).2 (mem_filter.mpr ⟨hYS hA,h⟩)))).trans
      (Nat.mul_le_mul_right n hQ)
  have hy' : (Y.card : ℝ) ≤ 4*n := by exact_mod_cast hy
  have hsplit : (Y.card : ℝ)+X.card=K.card := by
    exact_mod_cast (show Y.card+X.card=K.card from card_sdiff_add_card_eq_card (filter_subset _ _))
  have hBR : 20*(B.card : ℝ) ≤ n := by exact_mod_cast hB
  have hmul := mul_le_mul_of_nonneg_right hBR (show (0 : ℝ) ≤ n by positivity)
  have hnR : (820 : ℝ) ≤ n := by exact_mod_cast hn
  have hquad := mul_nonneg (show 0 ≤ (n : ℝ) by positivity)
    (show 0 ≤ (n : ℝ)-820 by linarith)
  apply family_bound_of_moderate_crooked_budget_at_820 hn hF hW
    (fun A hA => admissible_members_meet hF hA hWF)
  change (K.card : ℝ) ≤ _
  nlinarith only [hx,hy',hsplit,hmul,hquad,hnR]

private theorem leaf_pair_of_triple {A : Finset ℕ} {c : ℕ}
    (hA : A.card = 3) (hc : c ∈ A) : (A.erase c).card = 2 := by
  rw [card_erase_of_mem hc,hA]

/-- With two disjoint triple links, each omitter of the common point covers
one of the four cross pairs. -/
theorem short_core_disjoint_triple_links_at_820 {n c : ℕ}
    {F : Finset (Finset ℕ)} {W D B : Finset ℕ}
    (hn : 820 ≤ n) (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hWF : W ∈ F) (hW : W.card = 3) (hcW : c ∈ W)
    (hDF : D ∈ F) (hD : D.card = 3) (hcD : c ∈ D)
    (hdis : Disjoint (W.erase c) (D.erase c))
    (hBF : B ∈ F) (hcB : c ∉ B) (hB : 20*B.card ≤ n)
    (hgap : ∀ x ∈ W.erase c, ∀ y ∈ D.erase c,
      FixedPairGap (max x y-min x y)) :
    F.card ≤ n.choose 2+1 := by
  let Q := ((W.erase c) ×ˢ (D.erase c)).image (fun p => ({p.1,p.2} : Finset ℕ))
  have hQ : Q.card ≤ 4 := by
    refine card_image_le.trans_eq ?_
    rw [card_product,leaf_pair_of_triple hW hcW,leaf_pair_of_triple hD hcD]
  refine rooted_short_core_pair_budget_at_820 hn hF hc hWF hW.le hBF hcB hB hQ ?_ ?_
  · intro T hT
    obtain ⟨⟨x,y⟩,hq,rfl⟩ := mem_image.mp hT
    obtain ⟨hx,hy⟩ := mem_product.mp hq
    have hne : x ≠ y := fun he => disjoint_left.mp hdis hx (he.symm ▸ hy)
    have hg := hgap x hx y hy
    refine ⟨card_pair hne,?_⟩
    intro a ha b hb hab
    simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (lt_irrefl _ hab).elim
    · simpa only [max_eq_right hab.le,min_eq_left hab.le] using hg
    · simpa only [max_eq_left hab.le,min_eq_right hab.le] using hg
    · exact (lt_irrefl _ hab).elim
  · intro A hA hcA
    obtain ⟨x,hx⟩ := admissible_members_meet hF hA hWF
    obtain ⟨y,hy⟩ := admissible_members_meet hF hA hDF
    obtain ⟨hxA,hxW⟩ := mem_inter.mp hx
    obtain ⟨hyA,hyD⟩ := mem_inter.mp hy
    refine ⟨{x,y},mem_image.mpr ⟨(x,y),mem_product.mpr
      ⟨mem_erase.mpr ⟨fun he => hcA (he ▸ hxA),hxW⟩,
        mem_erase.mpr ⟨fun he => hcA (he ▸ hyA),hyD⟩⟩,rfl⟩,?_⟩
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hxA
    · exact (mem_singleton.mp hz).symm ▸ hyA

/-- With triangle links, an omitter of the common point covers an edge of
the triangle. -/
theorem short_core_triangle_links_at_820 {n c x y z : ℕ}
    {F : Finset (Finset ℕ)} {B : Finset ℕ}
    (hn : 820 ≤ n) (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxyF : ({c,x,y} : Finset ℕ) ∈ F) (hxzF : ({c,x,z} : Finset ℕ) ∈ F)
    (hyzF : ({c,y,z} : Finset ℕ) ∈ F)
    (hBF : B ∈ F) (hcB : c ∉ B) (hB : 20*B.card ≤ n)
    (hxyG : FixedPairGap (max x y-min x y)) (hxzG : FixedPairGap (max x z-min x z))
    (hyzG : FixedPairGap (max y z-min y z)) :
    F.card ≤ n.choose 2+1 := by
  let Q : Finset (Finset ℕ) := {{x,y},{x,z},{y,z}}
  have hw : ({c,x,y} : Finset ℕ).card ≤ 3 := by
    exact (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
  have hQ : Q.card ≤ 4 := by
    have h := (card_insert_le ({x,y} : Finset ℕ) ({{x,z},{y,z}} : Finset (Finset ℕ))).trans
      (Nat.add_le_add_right card_le_two 1)
    exact h.trans (by decide)
  refine rooted_short_core_pair_budget_at_820 hn hF hc hxyF hw hBF hcB hB hQ ?_ ?_
  · have key {a b : ℕ} (hab : a ≠ b) (hg : FixedPairGap (max a b-min a b)) :
        ({a,b} : Finset ℕ).card = 2 ∧
        ∀ i ∈ ({a,b} : Finset ℕ), ∀ j ∈ ({a,b} : Finset ℕ), i < j → FixedPairGap (j-i) := by
      refine ⟨card_pair hab,?_⟩
      intro i hi j hj hij
      simp only [mem_insert,mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact (lt_irrefl _ hij).elim
      · simpa only [min_eq_left hij.le,max_eq_right hij.le] using hg
      · simpa only [min_eq_right hij.le,max_eq_left hij.le] using hg
      · exact (lt_irrefl _ hij).elim
    intro T hT
    simp only [Q,mem_insert,mem_singleton] at hT
    rcases hT with rfl | rfl | rfl
    · exact key hxy hxyG
    · exact key hxz hxzG
    · exact key hyz hyzG
  · intro A hA hcA
    have hit {a b : ℕ} (h : ({c,a,b} : Finset ℕ) ∈ F) : a ∈ A ∨ b ∈ A := by
      obtain ⟨w,hw⟩ := admissible_members_meet hF hA h
      obtain ⟨hwA,hwP⟩ := mem_inter.mp hw
      simp only [mem_insert,mem_singleton] at hwP
      rcases hwP with rfl | rfl | rfl
      · exact (hcA hwA).elim
      · exact Or.inl hwA
      · exact Or.inr hwA
    have pair {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) : ({a,b} : Finset ℕ) ⊆ A := by
      intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact ha
      · exact hb
    by_cases hx : x ∈ A
    · rcases hit hyzF with hy | hz
      · exact ⟨{x,y},by simp [Q],pair hx hy⟩
      · exact ⟨{x,z},by simp [Q],pair hx hz⟩
    · exact ⟨{y,z},by simp [Q],pair ((hit hxyF).resolve_left hx) ((hit hxzF).resolve_left hx)⟩

/-- If the triples have exactly one common point, their links either
have two disjoint edges or contain a triangle. -/
theorem singleton_triple_core_with_checked_leaf_gaps_at_820 {n c : ℕ}
    {F : Finset (Finset ℕ)} {W B : Finset ℕ}
    (hn : 820 ≤ n) (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hWF : W ∈ F) (hW : W.card = 3)
    (hcommon : ∀ A ∈ F, A.card = 3 → c ∈ A)
    (hunique : ∀ x ∈ Icc 1 n, x ≠ c → ∃ A ∈ F, A.card = 3 ∧ x ∉ A)
    (hBF : B ∈ F) (hcB : c ∉ B) (hB : 20*B.card ≤ n)
    (hgap : ∀ x y : ℕ, x ≠ y → (∃ A ∈ F, A.card = 3 ∧ x ∈ A.erase c) →
      (∃ A ∈ F, A.card = 3 ∧ y ∈ A.erase c) → FixedPairGap (max x y-min x y)) :
    F.card ≤ n.choose 2+1 := by
  classical
  by_cases hd : ∃ A ∈ F, ∃ D ∈ F, A.card = 3 ∧ D.card = 3 ∧ Disjoint (A.erase c) (D.erase c)
  · obtain ⟨A,hA,D,hD,hsizeA,hsizeD,hdis⟩ := hd
    apply short_core_disjoint_triple_links_at_820 hn hF hc hA hsizeA (hcommon A hA hsizeA)
      hD hsizeD (hcommon D hD hsizeD) hdis hBF hcB hB
    intro x hx y hy
    exact hgap x y (fun he => disjoint_left.mp hdis hx (he.symm ▸ hy))
      ⟨A,hA,hsizeA,hx⟩ ⟨D,hD,hsizeD,hy⟩
  have meet A (hA : A ∈ F) (hsizeA : A.card = 3)
      D (hD : D ∈ F) (hsizeD : D.card = 3) :
      ∃ x, x ∈ A.erase c ∧ x ∈ D.erase c :=
    Finset.not_disjoint_iff.mp (fun h => hd ⟨A,hA,D,hD,hsizeA,hsizeD,h⟩)
  have hcW := hcommon W hWF hW
  obtain ⟨x,y,hxy,hWlink⟩ := card_eq_two.mp (leaf_pair_of_triple hW hcW)
  have hWx : x ∈ W.erase c := by simp [hWlink]
  have hWy : y ∈ W.erase c := by simp [hWlink]
  have hWx' := mem_erase.mp hWx
  have hWy' := mem_erase.mp hWy
  obtain ⟨A,hAF,hA,hxA⟩ := hunique x (mem_Icc.mpr (hF.1.1.1 W hWF x hWx'.2)) hWx'.1
  obtain ⟨D,hDF,hD,hyD⟩ := hunique y (mem_Icc.mpr (hF.1.1.1 W hWF y hWy'.2)) hWy'.1
  have hyA : y ∈ A.erase c := by
    obtain ⟨w,hwW,hwA⟩ := meet W hWF hW A hAF hA
    rw [hWlink] at hwW
    rcases mem_insert.mp hwW with rfl | hw
    · exact (hxA (mem_erase.mp hwA).2).elim
    · exact (mem_singleton.mp hw).symm ▸ hwA
  have hxD : x ∈ D.erase c := by
    obtain ⟨w,hwW,hwD⟩ := meet W hWF hW D hDF hD
    rw [hWlink] at hwW
    rcases mem_insert.mp hwW with rfl | hw
    · exact hwD
    · have he := mem_singleton.mp hw
      exact (hyD (he ▸ (mem_erase.mp hwD).2)).elim
  obtain ⟨z,hz⟩ := card_eq_one.mp (show ((A.erase c).erase y).card = 1 by
    rw [card_erase_of_mem hyA,leaf_pair_of_triple hA (hcommon A hAF hA)])
  have hAlink : A.erase c = {y,z} := by
    rw [← insert_erase hyA,hz]
  have hzA : z ∈ A.erase c := by simp [hAlink]
  have hxz : x ≠ z := fun he => hxA (he.symm ▸ (mem_erase.mp hzA).2)
  have hyz : y ≠ z := by
    have hzz : z ∈ (A.erase c).erase y := by simp [hz]
    exact (mem_erase.mp hzz).1.symm
  have hzD : z ∈ D.erase c := by
    obtain ⟨w,hwA,hwD⟩ := meet A hAF hA D hDF hD
    rw [hAlink] at hwA
    rcases mem_insert.mp hwA with rfl | hw
    · exact (hyD (mem_erase.mp hwD).2).elim
    · exact (mem_singleton.mp hw).symm ▸ hwD
  have hDlink : D.erase c = {x,z} := by
    have hs : ({x,z} : Finset ℕ) ⊆ D.erase c := by
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact hxD
      · exact (mem_singleton.mp hv).symm ▸ hzD
    exact (eq_of_subset_of_card_le hs (by
      rw [card_pair hxz,leaf_pair_of_triple hD (hcommon D hDF hD)])).symm
  have hxyF : ({c,x,y} : Finset ℕ) ∈ F := by
    rwa [← hWlink,insert_erase hcW]
  have hxzF : ({c,x,z} : Finset ℕ) ∈ F := by
    rwa [← hDlink,insert_erase (hcommon D hDF hD)]
  have hyzF : ({c,y,z} : Finset ℕ) ∈ F := by
    rwa [← hAlink,insert_erase (hcommon A hAF hA)]
  exact short_core_triangle_links_at_820 hn hF hc hxy hxz hyz hxyF hxzF hyzF hBF hcB hB
    (hgap x y hxy ⟨W,hWF,hW,hWx⟩ ⟨W,hWF,hW,hWy⟩)
    (hgap x z hxz ⟨W,hWF,hW,hWx⟩ ⟨A,hAF,hA,hzA⟩)
    (hgap y z hyz ⟨W,hWF,hW,hWy⟩ ⟨A,hAF,hA,hzA⟩)

/-- For a singleton short core, splitting central omitters by their first
possible roots avoids any fixed-pair gap assumptions. -/
theorem singleton_short_core_crooked_count {n c : ℕ} {E : ℝ}
    {F : Finset (Finset ℕ)} {W B : Finset ℕ}
    (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hWF : W ∈ F)
    (hshort : ∀ x ∈ W.erase c, ∃ D ∈ F, D.card ≤ 3 ∧ c ∈ D ∧ x ∉ D)
    (hBF : B ∈ F) (hcB : c ∉ B)
    (hE : ∀ x ∈ Icc 1 n, ((exceptionSlots n x n).card : ℝ) ≤ E) :
    ((crookedMembers F).card : ℝ) ≤ (B.card : ℝ)*n+((W.erase c).card : ℝ)*(2*n+E)+E := by
  classical
  let K := crookedMembers F
  let X := rootedMembers K c
  let Y := K \ X
  let L := W.erase c
  let Yx := fun x => rootedMembers Y x
  have hKF : K ⊆ F := filter_subset _ _
  have hXF : X ⊆ F := (filter_subset _ _).trans hKF
  have hYK : Y ⊆ K := sdiff_subset
  have hYc A (hA : A ∈ Y) : c ∉ A := fun h =>
    (mem_sdiff.mp hA).2 (mem_filter.mpr ⟨hYK hA,h⟩)
  have hxN := crooked_rows_hit_budget_with_slots hF hc (S := X)
    (fun _ h => h) hcB (fun A hA => admissible_members_meet hF (hXF hA) hBF)
  have hxR : (X.card : ℝ) ≤ (B.card : ℝ)*n+(exceptionSlots n c n).card := by exact_mod_cast hxN
  have hx := hxR.trans (add_le_add_left (hE c hc) _)
  have hcover : Y ⊆ L.biUnion Yx := by
    intro A hA
    obtain ⟨x,hx⟩ := admissible_members_meet hF (hKF (hYK hA)) hWF
    obtain ⟨hxA,hxW⟩ := mem_inter.mp hx
    exact mem_biUnion.mpr
      ⟨x,mem_erase.mpr ⟨fun he => hYc A hA (he ▸ hxA),hxW⟩,mem_filter.mpr ⟨hA,hxA⟩⟩
  have hlocal x (hxL : x ∈ L) : ((Yx x).card : ℝ) ≤ 2*n+E := by
    obtain ⟨D,hDF,hD,hcD,hxD⟩ := hshort x hxL
    have hxg : x ∈ Icc 1 n := mem_Icc.mpr (hF.1.1.1 W hWF x (mem_erase.mp hxL).2)
    have h := crooked_rows_hit_budget_with_slots hF hxg (S := Yx x) (B := D.erase c)
      (fun A hA => mem_filter.mpr ⟨hYK (mem_filter.mp hA).1,(mem_filter.mp hA).2⟩)
      (fun h => hxD (mem_erase.mp h).2) (by
        intro A hA
        have hAY := (mem_filter.mp hA).1
        obtain ⟨z,hz⟩ := admissible_members_meet hF (hKF (hYK hAY)) hDF
        obtain ⟨hzA,hzD⟩ := mem_inter.mp hz
        exact ⟨z,mem_inter.mpr ⟨hzA,mem_erase.mpr ⟨fun he => hYc A hAY (he ▸ hzA),hzD⟩⟩⟩)
    have hcard : ((D.erase c).card : ℝ) ≤ 2 := by
      exact_mod_cast (show (D.erase c).card ≤ 2 by rw [card_erase_of_mem hcD]; omega)
    have hr : ((Yx x).card : ℝ) ≤ ((D.erase c).card : ℝ)*n+(exceptionSlots n x n).card := by
      exact_mod_cast h
    exact hr.trans (add_le_add (mul_le_mul_of_nonneg_right hcard (by positivity)) (hE x hxg))
  have hy : (Y.card : ℝ) ≤ (L.card : ℝ)*(2*n+E) := by
    have hcount : Y.card ≤ ∑ x ∈ L, (Yx x).card :=
      (card_le_card hcover).trans card_biUnion_le
    have hcountR : (Y.card : ℝ) ≤ ∑ x ∈ L, ((Yx x).card : ℝ) := by exact_mod_cast hcount
    have hs := hcountR.trans (sum_le_sum hlocal)
    simpa only [sum_const,nsmul_eq_mul] using hs
  have hsplit : (Y.card : ℝ)+X.card=K.card := by
    exact_mod_cast (show Y.card+X.card=K.card from card_sdiff_add_card_eq_card (filter_subset _ _))
  change (K.card : ℝ) ≤ _
  linarith only [hx,hy,hsplit]

private theorem singleton_short_core_crooked_envelope {n c : ℕ} {E : ℝ}
    {F : Finset (Finset ℕ)} {W B : Finset ℕ}
    (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hWF : W ∈ F) (hW : W.card ≤ 3) (hcW : c ∈ W)
    (hshort : ∀ x ∈ W.erase c, ∃ D ∈ F, D.card ≤ 3 ∧ c ∈ D ∧ x ∉ D)
    (hBF : B ∈ F) (hcB : c ∉ B)
    (hE : ∀ x ∈ Icc 1 n, ((exceptionSlots n x n).card : ℝ) ≤ E) :
    ((crookedMembers F).card : ℝ) ≤ (B.card : ℝ)*n+4*n+3*E := by
  have h := singleton_short_core_crooked_count hF hc hWF hshort hBF hcB hE
  have hE0 : 0 ≤ E := (show (0 : ℝ) ≤ (exceptionSlots n c n).card by positivity).trans (hE c hc)
  have hl : ((W.erase c).card : ℝ) ≤ 2 := by
    exact_mod_cast (show (W.erase c).card ≤ 2 by rw [card_erase_of_mem hcW]; omega)
  have hm := mul_le_mul_of_nonneg_right hl (show (0 : ℝ) ≤ 2*n+E by positivity)
  linarith only [h,hm]

theorem singleton_short_core_small_central_omitter_at_820 {n c : ℕ}
    {F : Finset (Finset ℕ)} {W B : Finset ℕ}
    (hn : 820 ≤ n) (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hWF : W ∈ F) (hW : W.card ≤ 3) (hcW : c ∈ W)
    (hshort : ∀ x ∈ W.erase c, ∃ D ∈ F, D.card ≤ 3 ∧ c ∈ D ∧ x ∉ D)
    (hBF : B ∈ F) (hcB : c ∉ B) (hB : 115*B.card ≤ n) :
    F.card ≤ n.choose 2+1 := by
  have hK := singleton_short_core_crooked_envelope hF hc hWF hW hcW hshort hBF hcB
    (fun _ h => exception_slots_at_820 hn h)
  have hBR : 115*(B.card : ℝ) ≤ n := by exact_mod_cast hB
  have hmul := mul_le_mul_of_nonneg_right hBR (show (0 : ℝ) ≤ n by positivity)
  have hnR : (820 : ℝ) ≤ n := by exact_mod_cast hn
  have hquad := mul_nonneg (show 0 ≤ (n : ℝ) by positivity)
    (show 0 ≤ (n : ℝ)-820 by linarith)
  apply family_bound_of_moderate_crooked_budget_at_820 hn hF hW
    (fun A hA => admissible_members_meet hF hA hWF)
  nlinarith only [hK,hmul,hquad,hnR]

/-- In the tail the singleton short-core exclusion uses the square-root
omitter threshold with arbitrary leaf gaps. -/
theorem singleton_short_core_sqrt_omitter_at_1350 {n c : ℕ}
    {F : Finset (Finset ℕ)} {W B : Finset ℕ}
    (hn : 1350 ≤ n) (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hWF : W ∈ F) (hW : W.card ≤ 3) (hcW : c ∈ W)
    (hshort : ∀ x ∈ W.erase c, ∃ D ∈ F, D.card ≤ 3 ∧ c ∈ D ∧ x ∉ D)
    (hBF : B ∈ F) (hcB : c ∉ B) (hB : 400*B.card^2 ≤ 729*n) :
    F.card ≤ n.choose 2+1 := by
  have hK := singleton_short_core_crooked_envelope hF hc hWF hW hcW hshort hBF hcB
    (fun _ h => exception_slots_at_1350 hn h)
  have hBR : 400*(B.card : ℝ)^2 ≤ 729*(n : ℝ) := by exact_mod_cast hB
  have hnR : (1350 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 ≤ (n : ℝ) := by positivity
  have hquad := mul_nonneg hn0 (show 0 ≤ (n : ℝ)-1350 by linarith)
  have hs : (27*(B.card : ℝ))^2 ≤ (n : ℝ)^2 := by
    nlinarith only [hBR,hquad,hn0]
  have hsize : 27*(B.card : ℝ) ≤ n := (sq_le_sq₀ (by positivity) hn0).mp hs
  have hm := mul_le_mul_of_nonneg_right hsize hn0
  apply family_bound_of_crooked_envelope (m := 1350) (a := 4) (b := 1/27+3/73)
    (by decide) hn hF (by norm_num) (by norm_num) hW (fun A hA => admissible_members_meet hF hA hWF)
  nlinarith only [hK,hm]

#print axioms singleton_short_core_sqrt_omitter_at_1350

/-- Two triples sharing a pair supply two labels in every row missing both
anchors. The label gap can be checked separately from the contact gaps. -/
theorem common_pair_short_core_with_two_labels_at_820 {n u v x y : ℕ}
    {F : Finset (Finset ℕ)} {B D : Finset ℕ}
    (hn : 820 ≤ n) (hF : Admissible n F)
    (hu : u ∈ Icc 1 n) (hv : v ∈ Icc 1 n) (hxy : x < y)
    (hTx : ({u,v,x} : Finset ℕ) ∈ F) (hTy : ({u,v,y} : Finset ℕ) ∈ F)
    (hB : B ∈ F) (hBu : u ∉ B) (hD : D ∈ F) (hDv : v ∉ D)
    (hbudget : (FixedPairGap (y-x) ∧ 30*(B.card+D.card) ≤ n) ∨
      80*(B.card+D.card) ≤ n) :
    F.card ≤ n.choose 2+1 := by
  classical
  let K := crookedMembers F
  let X := rootedMembers K u
  let J := K \ X
  let Y := rootedMembers J v
  let Z := J \ Y
  have hKF : K ⊆ F := filter_subset _ _
  have hJK : J ⊆ K := sdiff_subset
  have hZJ : Z ⊆ J := sdiff_subset
  have hZY (A : Finset ℕ) (hA : A ∈ Z) : v ∉ A := fun h =>
    (mem_sdiff.mp hA).2 (mem_filter.mpr ⟨hZJ hA,h⟩)
  have hJu (A : Finset ℕ) (hA : A ∈ J) : u ∉ A := fun h =>
    (mem_sdiff.mp hA).2 (mem_filter.mpr ⟨hJK hA,h⟩)
  have hX := crooked_rows_hit_budget_48_at_820 hn hF hu (S := X) (B := B)
    (fun _ h => h) hBu
    (fun A hA => admissible_members_meet hF (hKF (mem_filter.mp hA).1) hB)
  have hY := crooked_rows_hit_budget_48_at_820 hn hF hv (S := Y) (B := D)
    (fun A hA => mem_filter.mpr ⟨hJK (mem_filter.mp hA).1,(mem_filter.mp hA).2⟩) hDv
    (fun A hA => admissible_members_meet hF (hKF (hJK (mem_filter.mp hA).1)) hD)
  have hZK : Z ⊆ K := hZJ.trans hJK
  have hZF : Z ⊆ F := hZK.trans hKF
  have hlabels A (hA : A ∈ Z) : x ∈ A ∧ y ∈ A := by
    have hit z (hT : ({u,v,z} : Finset ℕ) ∈ F) : z ∈ A := by
      obtain ⟨w,hw⟩ := admissible_members_meet hF (hZF hA) hT
      obtain ⟨hwA,hwT⟩ := mem_inter.mp hw
      simp only [mem_insert,mem_singleton] at hwT
      rcases hwT with rfl | rfl | rfl
      · exact (hJu A (hZJ hA) hwA).elim
      · exact (hZY A hA hwA).elim
      · exact hwA
    exact ⟨hit x hTx,hit y hTy⟩
  have hxg : x ∈ Icc 1 n := mem_Icc.mpr (hF.1.1.1 _ hTx x (by simp))
  have hyg : y ∈ Icc 1 n := mem_Icc.mpr (hF.1.1.1 _ hTy y (by simp))
  have hsplit : (K.card : ℝ) = (X.card : ℝ)+Y.card+Z.card := by
    have hJ : J.card+X.card=K.card := card_sdiff_add_card_eq_card (filter_subset _ _)
    have hZ : Z.card+Y.card=J.card := card_sdiff_add_card_eq_card (filter_subset _ _)
    exact_mod_cast (show K.card=X.card+Y.card+Z.card by omega)
  refine family_bound_of_moderate_crooked_budget_at_820 hn hF (W := {u,v,x})
    ((card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1))
    (fun A hA => admissible_members_meet hF hA hTx) ?_
  change (K.card : ℝ) ≤ _
  rcases hbudget with ⟨hgap,hs⟩ | hs
  · have h := fixed_pair_verified_gap_board_bound hF hZF hxy hgap hxg hyg
      (fun A hA z hz => mem_Icc.mpr (hF.1.1.1 A (hZF hA) z hz)) hlabels
      (fun A hA => (mem_filter.mp (hZK hA)).2)
    have hZ : (Z.card : ℝ) ≤ n := by
      rw [Nat.card_Icc,Nat.add_sub_cancel] at h
      exact_mod_cast h.trans (Nat.sub_le _ _)
    have hsR : 30*((B.card : ℝ)+D.card) ≤ n := by exact_mod_cast hs
    have hs' := mul_le_mul_of_nonneg_right hsR (show (0 : ℝ) ≤ n by positivity)
    nlinarith only [hX,hY,hZ,hsplit,hs',sq_nonneg (n : ℝ)]
  · have hZ := crooked_rows_hit_budget_48_at_820 hn hF hxg (S := Z) (B := {y})
      (fun A hA => mem_filter.mpr ⟨hZK hA,(hlabels A hA).1⟩)
      (by simpa only [mem_singleton] using hxy.ne)
      (fun A hA => ⟨y,mem_inter.mpr ⟨(hlabels A hA).2,mem_singleton_self _⟩⟩)
    have hsR : 80*((B.card : ℝ)+D.card) ≤ n := by exact_mod_cast hs
    have hs' := mul_le_mul_of_nonneg_right hsR (show (0 : ℝ) ≤ n by positivity)
    simp only [card_singleton,Nat.cast_one,one_mul] at hZ
    nlinarith only [hX,hY,hZ,hsplit,hs',sq_nonneg (n : ℝ)]

#print axioms common_pair_short_core_with_two_labels_at_820
#print axioms singleton_short_core_small_central_omitter_at_820
#print axioms singleton_triple_core_with_checked_leaf_gaps_at_820
#print axioms short_core_disjoint_triple_links_at_820
#print axioms short_core_triangle_links_at_820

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
