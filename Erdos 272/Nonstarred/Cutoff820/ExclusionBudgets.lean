import Nonstarred.Cutoff820.ContactPacking
import Nonstarred.Cutoff820.IncomparableSteps

namespace Erdos272.Nonstarred.Cutoff820

open Finset

theorem two_point_crooked_budget {n x y t : ℕ} {F S : Finset (Finset ℕ)}
    {U Bx By : Finset ℕ} (hF : Admissible n F) (hSF : S ⊆ F)
    (hU : ∀ A ∈ S, A ⊆ U) (hcover : ∀ A ∈ S, x ∈ A ∨ y ∈ A)
    (hBx : Bx ∈ F) (hx : x ∉ Bx) (hBy : By ∈ F) (hy : y ∉ By)
    (ht : ∀ A ∈ S, A.card ≤ t) (hNA : ∀ A ∈ S, ¬ NonemptyAP A) :
    S.card ≤ (contactSlots U x Bx).card + (localExceptionSlots n x t U).card +
      ((contactSlots (U.erase x) y By).card + (localExceptionSlots n y t (U.erase x)).card) := by
  classical
  let X := S.filter (fun A => x ∈ A)
  let Y := S.filter (fun A => x ∉ A)
  have hX : X ⊆ S := filter_subset _ _
  have hY : Y ⊆ S := filter_subset _ _
  have hxcount := arbitrary_board_contact_count hF (hX.trans hSF)
    (fun A hA => hU A (hX hA)) (fun _ hA => (mem_filter.mp hA).2)
    (fun _ hA => admissible_pair_meets hF (hSF (hX hA)) hBx) hx
    (fun A hA => ht A (hX hA)) (fun A hA => hNA A (hX hA))
  have hycount := arbitrary_board_contact_count hF (hY.trans hSF)
    (U := U.erase x)
    (fun A hA z hz => mem_erase.mpr ⟨fun he => (mem_filter.mp hA).2 (he ▸ hz), hU A (hY hA) hz⟩)
    (fun A hA => (hcover A (hY hA)).resolve_left (mem_filter.mp hA).2)
    (fun _ hA => admissible_pair_meets hF (hSF (hY hA)) hBy) hy
    (fun A hA => ht A (hY hA)) (fun A hA => hNA A (hY hA))
  have hpartition : X.card + Y.card = S.card := filter_card_add_filter_neg_card_eq_card _
  exact hpartition ▸ Nat.add_le_add hxcount hycount

def exclusiveContactBudget (n c t excluded : ℕ) (U B : Finset ℕ) : ℕ :=
  let H := contactSlots (U.erase excluded) c B
  H.card + (localExceptionSlots n c t (U.erase excluded) \ H).card

private theorem two_point_exclusive_crooked_budget {n x y t common : ℕ} {F S : Finset (Finset ℕ)}
    {U Bx By : Finset ℕ} (hF : Admissible n F) (hSF : S ⊆ F)
    (hU : ∀ A ∈ S, A ⊆ U) (hcover : ∀ A ∈ S, x ∈ A ∨ y ∈ A)
    (hBx : Bx ∈ F) (hx : x ∉ Bx) (hBy : By ∈ F) (hy : y ∉ By)
    (ht : ∀ A ∈ S, A.card ≤ t) (hNA : ∀ A ∈ S, ¬ NonemptyAP A)
    (hc : (S.filter (fun A => x ∈ A ∧ y ∈ A)).card ≤ common) :
    S.card ≤ common + exclusiveContactBudget n x t y U Bx +
      exclusiveContactBudget n y t x U By := by
  classical
  let C := S.filter (fun A => x ∈ A ∧ y ∈ A)
  let X := S.filter (fun A => y ∉ A)
  let Y := S.filter (fun A => x ∉ A)
  have hX : X ⊆ S := filter_subset _ _
  have hY : Y ⊆ S := filter_subset _ _
  have hxcount := arbitrary_board_contact_count_disjoint hF (hX.trans hSF) (U := U.erase y)
    (fun A hA z hz => mem_erase.mpr ⟨fun he => (mem_filter.mp hA).2 (he ▸ hz),hU A (hX hA) hz⟩)
    (fun A hA => (hcover A (hX hA)).resolve_right (mem_filter.mp hA).2)
    (fun _ hA => admissible_pair_meets hF (hSF (hX hA)) hBx) hx
    (fun A hA => ht A (hX hA)) (fun A hA => hNA A (hX hA))
  have hycount := arbitrary_board_contact_count_disjoint hF (hY.trans hSF) (U := U.erase x)
    (fun A hA z hz => mem_erase.mpr ⟨fun he => (mem_filter.mp hA).2 (he ▸ hz),hU A (hY hA) hz⟩)
    (fun A hA => (hcover A (hY hA)).resolve_left (mem_filter.mp hA).2)
    (fun _ hA => admissible_pair_meets hF (hSF (hY hA)) hBy) hy
    (fun A hA => ht A (hY hA)) (fun A hA => hNA A (hY hA))
  have hcover' : S ⊆ C ∪ X ∪ Y := by
    intro A hA
    by_cases hax : x ∈ A
    · by_cases hay : y ∈ A
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hA,hax,hay⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hA,hay⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hA,hax⟩)
  have hcount : S.card ≤ C.card + X.card + Y.card :=
    (card_le_card hcover').trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le C X) _))
  exact hcount.trans (Nat.add_le_add (Nat.add_le_add hc hxcount) hycount)

theorem two_point_prime_power_crooked_budget {n x y t p k : ℕ} {F S : Finset (Finset ℕ)}
    {U Bx By : Finset ℕ} (hF : Admissible n F) (hSF : S ⊆ F)
    (hxy : x < y) (hp : p.Prime) (hpow : y-x = p^k) (hxU : x ∈ U) (hyU : y ∈ U)
    (hU : ∀ A ∈ S, A ⊆ U) (hcover : ∀ A ∈ S, x ∈ A ∨ y ∈ A)
    (hBx : Bx ∈ F) (hx : x ∉ Bx) (hBy : By ∈ F) (hy : y ∉ By)
    (ht : ∀ A ∈ S, A.card ≤ t) (hNA : ∀ A ∈ S, ¬ NonemptyAP A) :
    S.card ≤ U.card - 2 + exclusiveContactBudget n x t y U Bx +
      exclusiveContactBudget n y t x U By := by
  refine two_point_exclusive_crooked_budget hF hSF hU hcover hBx hx hBy hy ht hNA ?_
  apply fixed_pair_prime_power_gap_board_bound hF ((filter_subset _ _).trans hSF)
    hxy hp hpow hxU hyU
  · intro A hA
    exact hU A (mem_filter.mp hA).1
  · intro A hA
    exact (mem_filter.mp hA).2
  · intro A hA
    exact hNA A (mem_filter.mp hA).1

theorem two_point_bracketed_crooked_budget {n x y t : ℕ} {F S : Finset (Finset ℕ)}
    {U Bx By : Finset ℕ} (hF : Admissible n F) (hSF : S ⊆ F)
    (hxy : x < y) (hxU : x ∈ U) (hyU : y ∈ U)
    (hU : ∀ A ∈ S, A ⊆ U) (hcover : ∀ A ∈ S, x ∈ A ∨ y ∈ A)
    (hbracket : ∀ A ∈ S, x ∈ A → y ∈ A → A ⊆ Icc x y)
    (hBx : Bx ∈ F) (hx : x ∉ Bx) (hBy : By ∈ F) (hy : y ∉ By)
    (ht : ∀ A ∈ S, A.card ≤ t) (hNA : ∀ A ∈ S, ¬ NonemptyAP A) :
    S.card ≤ U.card - 2 + exclusiveContactBudget n x t y U Bx +
      exclusiveContactBudget n y t x U By := by
  refine two_point_exclusive_crooked_budget hF hSF hU hcover hBx hx hBy hy ht hNA ?_
  apply fixed_pair_bracketed_board_bound hF ((filter_subset _ _).trans hSF) hxy hxU hyU
  · intro A hA
    exact hU A (mem_filter.mp hA).1
  · intro A hA
    obtain ⟨hAS,hxA,hyA⟩ := mem_filter.mp hA
    exact hbracket A hAS hxA hyA
  · intro A hA
    exact (mem_filter.mp hA).2
  · intro A hA
    exact hNA A (mem_filter.mp hA).1

theorem two_point_exclusion_from_local_budget {n x y genuine : ℕ}
    {F : Finset (Finset ℕ)} {Bx By : Finset ℕ} (hF : Admissible n F)
    (hcover : ∀ A ∈ F, x ∈ A ∨ y ∈ A) (hBx : Bx ∈ F) (hx : x ∉ Bx)
    (hBy : By ∈ F) (hy : y ∉ By)
    (hstock : (F \ crookedMembers F).card ≤ genuine)
    (hbudget :
      let U := Icc 1 n
      genuine + ((contactSlots U x Bx).card + (localExceptionSlots n x n U).card +
        ((contactSlots (U.erase x) y By).card + (localExceptionSlots n y n (U.erase x)).card))
          ≤ n.choose 2 + 1) :
    F.card ≤ n.choose 2 + 1 := by
  classical
  have hS : crookedMembers F ⊆ F := filter_subset _ _
  have hU A (hA : A ∈ crookedMembers F) : A ⊆ Icc 1 n :=
    fun z hz => mem_Icc.mpr (hF.1.1.1 A (hS hA) z hz)
  have hcrooked := two_point_crooked_budget hF hS hU
    (fun A hA => hcover A (hS hA)) hBx hx hBy hy
    (t := n) (fun A hA => by
      simpa [Nat.card_Icc] using card_le_card (hU A hA))
    (fun _ hA => (mem_filter.mp hA).2)
  rw [← card_sdiff_add_card_eq_card hS]
  exact (Nat.add_le_add hstock hcrooked).trans hbudget

/-- Pairs whose union with the root is absent as a three-point member. -/
def missingRootPairs (F : Finset (Finset ℕ)) (U : Finset ℕ) (c : ℕ) :
    Finset (Finset ℕ) := by
  classical
  exact (U.erase c).powersetCard 2 |>.filter
    (fun p => insert c p ∉ F)

private theorem avoider_missing_slots {n c : ℕ} {F : Finset (Finset ℕ)}
    {U K Z : Finset ℕ} (hF : Admissible n F) (hK : K ∈ F) (hcK : c ∉ K) (hZ : Z ⊆ U.erase c \ K) :
    Z.powersetCard 2 ⊆ missingRootPairs F U c := by
  classical
  intro p hp
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hp
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsub.trans (hZ.trans sdiff_subset),hcard⟩,?_⟩
  intro hA
  obtain ⟨z,hz⟩ := admissible_pair_meets hF hA hK
  obtain ⟨hzA,hzK⟩ := mem_inter.mp hz
  rcases mem_insert.mp hzA with rfl | hzp
  · exact hcK hzK
  · exact (mem_sdiff.mp (hZ (hsub hzp))).2 hzK

theorem two_avoider_missing_pairs {n c : ℕ} {F : Finset (Finset ℕ)}
    {U B D X Y : Finset ℕ} (hF : Admissible n F)
    (hB : B ∈ F) (hD : D ∈ F) (hcB : c ∉ B) (hcD : c ∉ D)
    (hX : X ⊆ U.erase c \ B) (hY : Y ⊆ U.erase c \ D) (hXY : Disjoint X Y) :
    X.card.choose 2 + Y.card.choose 2 ≤ (missingRootPairs F U c).card := by
  classical
  have hdis : Disjoint (X.powersetCard 2) (Y.powersetCard 2) := by
    rw [disjoint_left]
    intro p hp hq
    obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hp
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < p.card by omega)
    exact (disjoint_left.mp hXY) (hsub hz) ((mem_powersetCard.mp hq).1 hz)
  have hcount := card_le_card (union_subset (avoider_missing_slots hF hB hcB hX) (avoider_missing_slots hF hD hcD hY))
  rwa [card_union_of_disjoint hdis,card_powersetCard,card_powersetCard] at hcount

def enclosurePairs (L R : Finset ℕ) : Finset (Finset ℕ) :=
  (L ×ˢ R).image (fun p => {p.1,p.2})

private theorem local_enclosure_card_le {X L R : Finset ℕ} :
    (X.powersetCard 2 ∩ enclosurePairs L R).card ≤ (X ∩ L).card * (X ∩ R).card := by
  have hsub : X.powersetCard 2 ∩ enclosurePairs L R ⊆ enclosurePairs (X ∩ L) (X ∩ R) := by
    intro p hp
    obtain ⟨hpX,hpE⟩ := mem_inter.mp hp
    obtain ⟨⟨a,b⟩,hprod,rfl⟩ := mem_image.mp hpE
    obtain ⟨ha,hb⟩ := mem_product.mp hprod
    have hpair := (mem_powersetCard.mp hpX).1
    exact mem_image.mpr ⟨(a,b),mem_product.mpr
      ⟨mem_inter.mpr ⟨hpair (by simp),ha⟩,mem_inter.mpr ⟨hpair (by simp),hb⟩⟩,rfl⟩
  exact (card_le_card hsub).trans (card_image_le.trans_eq (card_product _ _))

theorem two_avoider_outside_enclosure_budget {n c : ℕ} {F : Finset (Finset ℕ)}
    {U B D X Y : Finset ℕ} (hF : Admissible n F)
    (hB : B ∈ F) (hD : D ∈ F) (hcB : c ∉ B) (hcD : c ∉ D)
    (hX : X ⊆ U.erase c \ B) (hY : Y ⊆ U.erase c \ D) (hXY : Disjoint X Y)
    (L R : Finset ℕ) :
    X.card.choose 2 + Y.card.choose 2 ≤
      (missingRootPairs F U c \ enclosurePairs L R).card +
      (X ∩ L).card * (X ∩ R).card + (Y ∩ L).card * (Y ∩ R).card := by
  classical
  let C := enclosurePairs L R
  let P := X.powersetCard 2
  let Q := Y.powersetCard 2
  have hp : P \ C ⊆ missingRootPairs F U c \ C :=
    fun _ hp => mem_sdiff.mpr ⟨avoider_missing_slots hF hB hcB hX (mem_sdiff.mp hp).1,
      (mem_sdiff.mp hp).2⟩
  have hq : Q \ C ⊆ missingRootPairs F U c \ C :=
    fun _ hp => mem_sdiff.mpr ⟨avoider_missing_slots hF hD hcD hY (mem_sdiff.mp hp).1,
      (mem_sdiff.mp hp).2⟩
  have hd : Disjoint (P \ C) (Q \ C) := by
    rw [disjoint_left]
    intro p hp hq
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp (mem_sdiff.mp hp).1
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < p.card by omega)
    exact (disjoint_left.mp hXY) (hsub hz) ((mem_powersetCard.mp (mem_sdiff.mp hq).1).1 hz)
  have hmiss := card_le_card (union_subset hp hq)
  rw [card_union_of_disjoint hd] at hmiss
  have hx : (P \ C).card + (P ∩ C).card = X.card.choose 2 := by
    rw [← card_union_of_disjoint (disjoint_sdiff_inter _ _), sdiff_union_inter,card_powersetCard]
  have hy : (Q \ C).card + (Q ∩ C).card = Y.card.choose 2 := by
    rw [← card_union_of_disjoint (disjoint_sdiff_inter _ _), sdiff_union_inter,card_powersetCard]
  have hcx : (P ∩ C).card ≤ (X ∩ L).card * (X ∩ R).card := local_enclosure_card_le
  have hcy : (Q ∩ C).card ≤ (Y ∩ L).card * (Y ∩ R).card := local_enclosure_card_le
  change X.card.choose 2 + Y.card.choose 2 ≤
    (missingRootPairs F U c \ C).card + (X ∩ L).card * (X ∩ R).card +
      (Y ∩ L).card * (Y ∩ R).card
  omega

private theorem noninterval_avoiders_exact_partition {n c : ℕ} {F : Finset (Finset ℕ)}
    {B D : Finset ℕ} (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hB : B ∈ F) (hD : D ∈ F) (hne : B ≠ D) (hcB : c ∉ B)
    (hgap : ¬ ∀ x ∈ B ∩ D, ∀ y ∈ B ∩ D, Icc x y ⊆ B ∩ D) :
    ∃ X Y : Finset ℕ, X ⊆ (Icc 1 n).erase c \ B ∧ Y ⊆ (Icc 1 n).erase c \ D ∧
      Disjoint X Y ∧ X.card + Y.card = n - 1 - (n+1)/2 := by
  let V := (Icc 1 n).erase c
  let X := V \ B
  let Y := (V \ D) ∩ B
  have hBD : B ∩ D ⊆ V := by
    intro z hz
    obtain ⟨hzB,_⟩ := mem_inter.mp hz
    exact mem_erase.mpr ⟨fun he => hcB (he ▸ hzB),mem_Icc.mpr (hF.1.1.1 B hB z hzB)⟩
  have hshort : (B ∩ D).card ≤ (n+1)/2 := by
    by_contra! ht
    exact hgap (long_ap_convex (hBD.trans (erase_subset _ _)) (hF.1.1.2 B hB D hD hne) ht)
  have hV : V.card = n-1 := by
    dsimp [V]
    rw [card_erase_of_mem hc,Nat.card_Icc]
    omega
  have hdis : Disjoint X Y := by
    rw [disjoint_left]
    intro z hzX hzY
    exact (mem_sdiff.mp hzX).2 (mem_inter.mp hzY).2
  have hsplit : X ∪ Y = V \ (B ∩ D) := by
    ext z
    simp only [X,Y,mem_union,mem_sdiff,mem_inter]
    tauto
  have hsum : n - 1 - (n+1)/2 ≤ (X ∪ Y).card := by
    rw [hsplit,card_sdiff hBD,hV]
    omega
  obtain ⟨W,hW,hcard⟩ := exists_subset_card_eq hsum
  have hparts : (W ∩ X) ∪ (W ∩ Y) = W := by
    rw [← inter_union_distrib_left,inter_eq_left.mpr hW]
  have hdis' : Disjoint (W ∩ X) (W ∩ Y) := hdis.mono inter_subset_right inter_subset_right
  have hsum' := card_union_of_disjoint hdis'
  rw [hparts,hcard] at hsum'
  exact ⟨W ∩ X,W ∩ Y,inter_subset_right,
    inter_subset_right.trans inter_subset_left,hdis',hsum'.symm⟩

theorem noninterval_avoiders_missing_pair_partition {n c : ℕ} {F : Finset (Finset ℕ)}
    {B D : Finset ℕ} (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hB : B ∈ F) (hD : D ∈ F) (hne : B ≠ D) (hcB : c ∉ B) (hcD : c ∉ D)
    (hgap : ¬ ∀ x ∈ B ∩ D, ∀ y ∈ B ∩ D, Icc x y ⊆ B ∩ D) :
    ∃ a b : ℕ, n - 1 - (n+1)/2 ≤ a + b ∧
      a.choose 2 + b.choose 2 ≤ (missingRootPairs F (Icc 1 n) c).card := by
  obtain ⟨X,Y,hX,hY,hdis,hcard⟩ :=
    noninterval_avoiders_exact_partition hF hc hB hD hne hcB hgap
  exact ⟨X.card,Y.card,hcard.ge,two_avoider_missing_pairs hF hB hD hcB hcD hX hY hdis⟩

private theorem twice_choose_two (a : ℕ) :
    2 * (a.choose 2 : ℤ) = (a : ℤ) * (a - 1) := by
  cases a with
  | zero => simp
  | succ a =>
      have h := Nat.succ_mul_choose_eq a 1
      rw [Nat.choose_one_right] at h
      have h' := congrArg (fun x : ℕ => (x : ℤ)) h
      push_cast at h'
      simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
      simp only [Nat.succ_eq_add_one] at h'
      nlinarith only [h']

private theorem wing_count_le {X L R : Finset ℕ} (hLR : Disjoint L R) :
    (X ∩ L).card + (X ∩ R).card ≤ X.card := by
  have hd : Disjoint (X ∩ L) (X ∩ R) := hLR.mono inter_subset_right inter_subset_right
  rw [← card_union_of_disjoint hd]
  exact card_le_card (union_subset inter_subset_left inter_subset_left)

theorem two_avoider_outside_enclosure_quadratic {n c : ℕ} {F : Finset (Finset ℕ)}
    {U B D X Y L R : Finset ℕ} (hF : Admissible n F)
    (hB : B ∈ F) (hD : D ∈ F) (hcB : c ∉ B) (hcD : c ∉ D)
    (hX : X ⊆ U.erase c \ B) (hY : Y ⊆ U.erase c \ D) (hXY : Disjoint X Y)
    (hLR : Disjoint L R) :
    let q : ℤ := X.card + Y.card
    let w : ℤ := (X ∩ L).card + (X ∩ R).card + (Y ∩ L).card + (Y ∩ R).card
    let m : ℤ := (missingRootPairs F U c \ enclosurePairs L R).card
    (4*q-w)^2 ≤ 64*m+32*q+2*w^2 := by
  dsimp only
  let a : ℤ := X.card
  let b : ℤ := Y.card
  let l : ℤ := (X ∩ L).card
  let r : ℤ := (X ∩ R).card
  let s : ℤ := (Y ∩ L).card
  let t : ℤ := (Y ∩ R).card
  let m : ℤ := (missingRootPairs F U c \ enclosurePairs L R).card
  change (4*(a+b)-(l+r+s+t))^2 ≤ 64*m+32*(a+b)+2*(l+r+s+t)^2
  have hstock := two_avoider_outside_enclosure_budget hF hB hD hcB hcD hX hY hXY L R
  have hstockZ : (X.card.choose 2 : ℤ) + (Y.card.choose 2 : ℤ) ≤ m + l*r + s*t := by
    dsimp only [m,l,r,s,t]
    exact_mod_cast hstock
  have hla : l+r ≤ a := by
    dsimp only [l,r,a]
    exact_mod_cast (wing_count_le (X := X) hLR)
  have hlb : s+t ≤ b := by
    dsimp only [s,t,b]
    exact_mod_cast (wing_count_le (X := Y) hLR)
  have h₁ := mul_nonneg (show 0 ≤ l+r by positivity) (show 0 ≤ a-(l+r) by omega)
  have h₂ := mul_nonneg (show 0 ≤ s+t by positivity) (show 0 ≤ b-(s+t) by omega)
  have h₃ := mul_nonneg (show 0 ≤ l+r by positivity) (show 0 ≤ s+t by positivity)
  have ha : 2 * (X.card.choose 2 : ℤ) = a*(a-1) := twice_choose_two X.card
  have hb : 2 * (Y.card.choose 2 : ℤ) = b*(b-1) := twice_choose_two Y.card
  nlinarith only [hstockZ,ha,hb,h₁,h₂,h₃,sq_nonneg (l-r),sq_nonneg (s-t),
    sq_nonneg ((4*a-(l+r))-(4*b-(s+t)))]

theorem noninterval_avoiders_outside_enclosure {n c : ℕ} {F : Finset (Finset ℕ)}
    {B D L R : Finset ℕ} (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hB : B ∈ F) (hD : D ∈ F) (hne : B ≠ D) (hcB : c ∉ B) (hcD : c ∉ D)
    (hgap : ¬ ∀ x ∈ B ∩ D, ∀ y ∈ B ∩ D, Icc x y ⊆ B ∩ D) (hLR : Disjoint L R) :
    let q : ℕ := n - 1 - (n+1)/2
    let m : ℤ := (missingRootPairs F (Icc 1 n) c \ enclosurePairs L R).card
    ∃ w : ℕ, w ≤ q ∧ w ≤ L.card + R.card ∧
      (4*(q : ℤ)-w)^2 ≤ 64*m+32*q+2*(w : ℤ)^2 := by
  dsimp only
  obtain ⟨X,Y,hX,hY,hdis,hq⟩ := noninterval_avoiders_exact_partition hF hc hB hD hne hcB hgap
  let w := (X ∩ L).card + (X ∩ R).card + (Y ∩ L).card + (Y ∩ R).card
  have hcount (Z : Finset ℕ) : (X ∩ Z).card + (Y ∩ Z).card ≤ Z.card := by
    rw [← card_union_of_disjoint (hdis.mono inter_subset_left inter_subset_left)]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  refine ⟨w,?_,?_,?_⟩
  · have ha := wing_count_le (X := X) hLR
    have hb := wing_count_le (X := Y) hLR
    dsimp only [w]
    omega
  · dsimp only [w]
    have ha := hcount L
    have hb := hcount R
    omega
  · have h := two_avoider_outside_enclosure_quadratic hF hB hD hcB hcD hX hY hdis hLR
    dsimp only at h
    have hq' : (X.card : ℤ) + Y.card = ((n - 1 - (n+1)/2 : ℕ) : ℤ) := by exact_mod_cast hq
    rw [hq'] at h
    simpa only [w,Nat.cast_add] using h

theorem noninterval_avoiders_missing_pairs_quadratic {n c : ℕ} {F : Finset (Finset ℕ)}
    {B D : Finset ℕ} (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hB : B ∈ F) (hD : D ∈ F) (hne : B ≠ D) (hcB : c ∉ B) (hcD : c ∉ D)
    (hgap : ¬ ∀ x ∈ B ∩ D, ∀ y ∈ B ∩ D, Icc x y ⊆ B ∩ D) :
    let q : ℕ := n - 1 - (n+1)/2
    q * (q - 2) ≤ 4 * (missingRootPairs F (Icc 1 n) c).card := by
  dsimp only
  let q := n - 1 - (n+1)/2
  change q * (q - 2) ≤ _
  by_cases hq : q ≤ 2
  · rw [Nat.sub_eq_zero_of_le hq,Nat.mul_zero]
    exact Nat.zero_le _
  obtain ⟨a,b,hab,hcount⟩ := noninterval_avoiders_missing_pair_partition hF hc hB hD hne hcB hcD hgap
  have hgap' : q ≤ a + b := hab
  have hgapZ : (q : ℤ) ≤ (a : ℤ) + b := by exact_mod_cast hgap'
  have hqZ : (2 : ℤ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
  have hcountZ : (a.choose 2 : ℤ) + (b.choose 2 : ℤ) ≤
      (missingRootPairs F (Icc 1 n) c).card := by exact_mod_cast hcount
  have hmono := mul_nonneg (show 0 ≤ (a : ℤ) + b - q by linarith)
    (show 0 ≤ (a : ℤ) + b + q - 2 by linarith)
  have hresult : (q : ℤ) * ((q : ℤ) - 2) ≤ 4 * (missingRootPairs F (Icc 1 n) c).card := by
    nlinarith only [twice_choose_two a,twice_choose_two b,hcountZ,hmono,
      sq_nonneg ((a : ℤ) - b)]
  apply Int.ofNat_le.mp
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  have hcast : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := by
    exact Int.ofNat_sub (show 2 ≤ q by omega)
  rw [hcast]
  exact hresult

#print axioms two_point_crooked_budget
#print axioms two_point_exclusive_crooked_budget
#print axioms two_point_prime_power_crooked_budget
#print axioms two_point_bracketed_crooked_budget
#print axioms two_point_exclusion_from_local_budget
#print axioms noninterval_avoiders_missing_pair_partition
#print axioms noninterval_avoiders_missing_pairs_quadratic
#print axioms two_avoider_missing_pairs
#print axioms two_avoider_outside_enclosure_budget
#print axioms two_avoider_outside_enclosure_quadratic
#print axioms noninterval_avoiders_outside_enclosure

end Erdos272.Nonstarred.Cutoff820
