import Nonstarred.Cutoff820.CoreThreshold.Weighted

namespace Erdos272.Nonstarred.Cutoff820

open Finset

private theorem common_interval_endpoints {n : ℕ} {F S : Finset (Finset ℕ)}
    (hF : Admissible n F) (hSF : S ⊆ F) (hS : ∀ A ∈ S, APWithStep A 1)
    (hne : S.Nonempty) :
    ∃ c : ℕ, ∃ a b : Finset ℕ → ℕ,
      ∀ A ∈ S, A = Icc (a A) (b A) ∧
        1 ≤ a A ∧ a A ≤ c ∧ c ≤ b A ∧ b A ≤ n := by
  classical
  have existsEnds A : ∃ a b : ℕ, A ∈ S → a ≤ b ∧ A = Icc a b := by
    by_cases hA : A ∈ S
    · obtain ⟨a,k,hk,hrep⟩ := hS A hA
      refine ⟨a,a+k-1,fun _ => ⟨by omega,?_⟩⟩
      ext x
      simp only [hrep,mem_Icc,Nat.mul_one]
      constructor
      · rintro ⟨i,hi,rfl⟩
        omega
      · intro hx
        exact ⟨x-a,by omega,by omega⟩
    · exact ⟨0,0,fun h => (hA h).elim⟩
  choose a b hab using existsEnds
  have memEnds (A : Finset ℕ) (hA : A ∈ S) (x : ℕ) :
      x ∈ A ↔ a A ≤ x ∧ x ≤ b A :=
    (Finset.ext_iff.mp (hab A hA).2 x).trans mem_Icc
  obtain ⟨D,hD,hmax⟩ := exists_max_image S a hne
  have hm A (hA : A ∈ S) : ∃ x, x ∈ A ∧ x ∈ D := by
    by_cases h : A = D
    · have haA : a A ∈ A := (memEnds A hA _).mpr ⟨le_rfl,(hab A hA).1⟩
      exact ⟨a A,haA,by rwa [← h]⟩
    · obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr
        (nonemptyAP_ne_empty (hF.1.1.2 A (hSF hA) D (hSF hD) h))
      exact ⟨x,mem_inter.mp hx⟩
  have hcentre A (hA : A ∈ S) : a A ≤ a D ∧ a D ≤ b A := by
    obtain ⟨x,hxA,hxD⟩ := hm A hA
    rw [(hab A hA).2] at hxA
    rw [(hab D hD).2] at hxD
    exact ⟨hmax A hA,(mem_Icc.mp hxD).1.trans (mem_Icc.mp hxA).2⟩
  refine ⟨a D,a,b,?_⟩
  intro A hA
  obtain ⟨hl,hr⟩ := hcentre A hA
  have hL : a A ∈ A := (memEnds A hA _).mpr ⟨le_rfl,(hab A hA).1⟩
  have hR : b A ∈ A := (memEnds A hA _).mpr ⟨(hab A hA).1,le_rfl⟩
  exact ⟨(hab A hA).2,(hF.1.1.1 A (hSF hA) _ hL).1,hl,hr,
    (hF.1.1.1 A (hSF hA) _ hR).2⟩

private theorem genuine_stock_saves_at_step_one {n cap loss : ℕ}
    {F S : Finset (Finset ℕ)} (hn : 3 ≤ n) (hF : Admissible n F)
    (hSF : S ⊆ F) (hS : ∀ A ∈ S, 3 ≤ A.card ∧ NonemptyAP A)
    (hcap : ∀ T ⊆ S, (∀ A ∈ T, APWithStep A 1) → T.card ≤ cap)
    (hloss : cap+loss ≤ (n+1)^2/4-3) :
    S.card+loss ≤ genuineStock n := by
  have h := genuine_ap_stock_bound_with_savings
    (saving := fun d => if d = 1 then loss else 0) hF hSF hS (by
      intro d hd T hTS hT
      by_cases he : d = 1
      · subst d
        simp only [if_pos rfl,Nat.div_one]
        have hN : n-1+2 = n+1 := by omega
        rw [hN]
        exact (Nat.add_le_add_right
          (hcap T hTS (fun A hA => (hT A hA).2)) _).trans hloss
      · simpa [he] using fixed_step_genuine_stock hF (hTS.trans hSF) (mem_Icc.mp hd).1 hT)
  rwa [sum_ite_eq',if_pos (show 1 ∈ Icc 1 ((n-1)/2) by exact mem_Icc.mpr ⟨le_rfl,by omega⟩)] at h

/-- A short interval missing c and a long one containing c are both
forbidden. Use the corner far from c in the endpoint rectangle. -/
private theorem interval_corner {n c t : ℕ} {F T : Finset (Finset ℕ)}
    (hn : 820 ≤ n) (ht : 50*t ≤ 3*n) (hF : Admissible n F)
    (hTF : T ⊆ F) (hT : ∀ A ∈ T, APWithStep A 1)
    (hshort : ∀ A ∈ T, A.card < t → c ∈ A)
    (hlong : ∀ A ∈ T, c ∈ A → 50*A.card < 47*n) :
    T.card + t.choose 2 ≤ (n+1)^2/4 := by
  classical
  have hsm : t.choose 2 ≤ t*t := by
    rw [Nat.choose_two_right]
    have := Nat.mul_le_mul_left t (Nat.sub_le t 1)
    omega
  have ht2 : 10*t ≤ n := by omega
  have hs := Nat.mul_le_mul ht2 ht2
  have hnt := Nat.mul_le_mul_right n ht2
  have hnn := Nat.mul_le_mul_right n hn
  by_cases hne : T.Nonempty
  · obtain ⟨d,a,b,hab⟩ := common_interval_endpoints hF hTF hT hne
    let V := Icc 1 d ×ˢ Icc d n
    let M := T.image (fun A => (a A,b A))
    have hm : M ⊆ V := by
      intro p hp
      obtain ⟨A,hA,rfl⟩ := mem_image.mp hp
      obtain ⟨_,ha,hl,hr,hb⟩ := hab A hA
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨ha,hl⟩,mem_Icc.mpr ⟨hr,hb⟩⟩
    have hc : M.card = T.card := by
      apply card_image_of_injOn
      intro A hA C hC he
      have ha : a A = a C := congrArg Prod.fst he
      have hb : b A = b C := congrArg Prod.snd he
      exact ((hab A hA).1.trans (by rw [ha,hb])).trans (hab C hC).1.symm
    have hv : V.card = d*(n+1-d) := by simp [V,Nat.card_Icc]
    obtain ⟨A,hA⟩ := hne
    obtain ⟨_,_,_,hr,hb⟩ := hab A hA
    have heq : n+1-d+d = n+1 := by omega
    by_cases hmid : 2*t ≤ d ∧ d+2*t ≤ n+1
    · let U := (range t).sigma (fun i => range i)
      let f : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p =>
        if t ≤ c ∧ c+t ≤ n+1 then (1+p.2,n-(p.1-1-p.2))
        else (d-p.2,d+(p.1-1-p.2))
      have hcard : U.card = t.choose 2 := by
        simp only [U,card_sigma,card_range,sum_range_id,Nat.choose_two_right]
      have hi : U.card ≤ (V \ M).card := by
        apply card_le_card_of_injOn f
        · intro p hp
          obtain ⟨hi,hj⟩ := mem_sigma.mp hp
          simp only [mem_range] at hi hj
          refine mem_sdiff.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ?_,mem_Icc.mpr ?_⟩,?_⟩
          · unfold f
            split <;> constructor <;> omega
          · unfold f
            split <;> constructor <;> omega
          · intro h
            obtain ⟨C,hC,hpair⟩ := mem_image.mp h
            have ha := congrArg Prod.fst hpair
            have hb' := congrArg Prod.snd hpair
            have hmem : c ∈ C ↔ a C ≤ c ∧ c ≤ b C := (Finset.ext_iff.mp (hab C hC).1 c).trans mem_Icc
            have hsize : C.card = b C+1-a C := (congrArg Finset.card (hab C hC).1).trans (by rw [Nat.card_Icc])
            unfold f at ha hb'
            by_cases hh : t ≤ c ∧ c+t ≤ n+1
            · simp only [if_pos hh] at ha hb'
              have := hlong C hC (hmem.mpr ⟨by omega,by omega⟩)
              omega
            · simp only [if_neg hh] at ha hb'
              have := hmem.mp (hshort C hC (by omega))
              omega
        · rintro ⟨i,j⟩ hp ⟨k,l⟩ hq he
          change (⟨i,j⟩ : Σ _ : ℕ, ℕ) ∈ U at hp
          change (⟨k,l⟩ : Σ _ : ℕ, ℕ) ∈ U at hq
          simp only [U,mem_sigma,mem_range] at hp hq
          have hh : i = k ∧ j = l := by
            unfold f at he
            split_ifs at he <;> simp only [Prod.mk.injEq] at he <;> constructor <;> omega
          rw [hh.1,hh.2]
      have hsum := card_sdiff_add_card_eq_card hm
      rw [hv,hc] at hsum
      rw [hcard] at hi
      have hbal : 4*(d*(n+1-d)) ≤ (n+1)^2 := by
        have hz := four_mul_le_sq_add d (n+1-d)
        rw [Nat.mul_assoc,Nat.add_comm d (n+1-d),heq] at hz
        exact hz
      omega
    · have hbound := card_le_card hm
      rw [hc,hv] at hbound
      have hsmall : T.card ≤ 2*t*(n+1) := by
        by_cases h : d ≤ 2*t
        · exact hbound.trans (Nat.mul_le_mul h (Nat.sub_le _ _))
        · rw [Nat.mul_comm d] at hbound
          exact hbound.trans (Nat.mul_le_mul (by omega) (by omega))
      have : 4*(T.card+t.choose 2) ≤ (n+1)^2 := by nlinarith
      omega
  · rw [not_nonempty_iff_eq_empty.mp hne,card_empty,zero_add]
    have : 4*t.choose 2 ≤ (n+1)^2 := by nlinarith
    omega

theorem short_core_corner_exclusion {n k c : ℕ} {F : Finset (Finset ℕ)}
    {W B : Finset ℕ} (hn : 820 ≤ n) (hF : Admissible n F)
    (hk : 2 ≤ k) (hcore : shortCore n F k = {c})
    (hw : W ∈ F) (hs : W.card ≤ k) (hcost : (W.card-1)*(k-1) ≤ 9)
    (hB : B ∈ F) (hcB : c ∉ B) (hb : 50*B.card ≤ 3*n)
    (hmin : ∀ A ∈ F, c ∉ A → B.card ≤ A.card)
    (hbudget : (5670*B.card+11000*((W.card-1)*(k-1)))*n ≤
      coreAllowance n*n + 6000*(B.card.choose 2-3)) :
    F.card ≤ n.choose 2+1 := by
  by_cases h : B.card < 3
  · apply core_level_no_loss hn hF hk hcore hw hs hB hcB
    unfold coreAllowance
    split <;> omega
  by_contra! hlarge
  apply not_le_of_gt hlarge
  refine core_level_budget hn hF hk hcore hw hs hB hcB (by omega) ?_ hbudget
  intro P hP hp
  have ht : 3 ≤ B.card.choose 2 := by
    rw [Nat.choose_two_right]
    have := Nat.mul_le_mul (show 3 ≤ B.card by omega) (show 2 ≤ B.card-1 by omega)
    omega
  have hle : B.card.choose 2 ≤ (n+1)^2/4 := by
    rw [Nat.choose_two_right]
    have := Nat.mul_le_mul_left B.card (Nat.sub_le B.card 1)
    have hsq := Nat.mul_le_mul hb hb
    have : 2*(B.card*(B.card-1)) ≤ (n+1)^2 := by nlinarith
    omega
  refine genuine_stock_saves_at_step_one (cap := (n+1)^2/4-B.card.choose 2)
    (by omega) hF hP hp ?_ (by omega)
  intro T hT ha
  have hm := interval_corner (t := B.card) (c := c) hn hb hF (hT.trans hP) ha (by
    intro A hA hsize
    by_contra he
    exact not_le_of_gt hsize (hmin A (hP (hT hA)) he)) (by
      intro A hA hcA
      apply lt_of_not_ge
      intro hlen
      exact not_le_of_gt hlarge (long_rooted_progression hn hF hk hcore hw hs hcost
        (hP (hT hA)) hcA (hp A (hT hA)).2 hlen))
  omega

private theorem corner_budget {n b q : ℕ} (hn : 820 ≤ n)
    (hcase : (205*b ≤ 12*n ∧ q ≤ 4) ∨ (820*b ≤ 43*n ∧ q ≤ 6) ∨
      (820*b ≤ 37*n ∧ q ≤ 9)) :
    (5670*b+11000*q)*n ≤ coreAllowance n*n+6000*(b.choose 2-3) := by
  by_cases h : 1350 ≤ n
  · have hh : 5670*b+11000*q ≤ coreAllowance n := by
      unfold coreAllowance
      rw [if_neg (not_lt_of_ge h)]
      omega
    exact (Nat.mul_le_mul_right n hh).trans (Nat.le_add_right _ _)
  unfold coreAllowance
  rw [if_pos (by omega : n < 1350)]
  have hchoose : b*b ≤ 2*(b.choose 2-3)+b+7 := by
    rw [Nat.choose_two_right,Nat.mul_sub b b 1,Nat.mul_one]
    omega
  have ht : (5670*b+11000*q)*n+102720*n ≤ 501*n*n+6000*(b.choose 2-3) := by
    have h3 := Nat.mul_le_mul_right n hn
    have h4 := two_mul_le_add_sq (205*b) (12*n)
    rcases hcase with ⟨hb,hq⟩ | ⟨hb,hq⟩ | ⟨hb,hq⟩ <;>
      linarith only [Nat.mul_le_mul_right n hb,Nat.mul_le_mul_right n hq,h3,h4,hchoose,hn,hb]
  refine le_trans ?_ (Nat.add_le_add_right
    (Nat.mul_le_mul_right n (le_max_right 327500 (501*n-102720))) _)
  rw [Nat.sub_mul]
  omega

theorem singleton_three_corner {n c : ℕ} {F : Finset (Finset ℕ)} {B : Finset ℕ}
    (hn : 820 ≤ n) (hF : Admissible n F) (hcore : shortCore n F 3 = {c})
    (hB : B ∈ F) (hcB : c ∉ B) (hb : 205*B.card ≤ 12*n) :
    F.card ≤ n.choose 2+1 := by
  classical
  let T := F.filter (fun A => c ∉ A)
  obtain ⟨D,hD,hmin⟩ := exists_min_image T Finset.card
    (show T.Nonempty from ⟨B,mem_filter.mpr ⟨hB,hcB⟩⟩)
  have hd := hmin B (mem_filter.mpr ⟨hB,hcB⟩)
  obtain ⟨W,hw,hs⟩ := exists_small_row_at_first_contact (n := n) (F := F)
    (r := 3) (by omega) (by simp [hcore])
  exact short_core_corner_exclusion hn hF (by decide : 2 ≤ 3) hcore hw hs
    (by omega) (mem_filter.mp hD).1 (mem_filter.mp hD).2 (by omega)
    (fun A ha hm => hmin A (mem_filter.mpr ⟨ha,hm⟩))
    (corner_budget hn (Or.inl ⟨by omega,by omega⟩))

/-- A row of size at most three gives the six-pair rate even when
several sites survive at level three. Otherwise a four-row costs nine. -/
theorem level_four_corner {n c : ℕ} {F : Finset (Finset ℕ)} {W B : Finset ℕ}
    (hn : 820 ≤ n) (hF : Admissible n F) (hcore : shortCore n F 4 = {c})
    (hw : W ∈ F) (hs : W.card ≤ 4)
    (hB : B ∈ F) (hcB : c ∉ B)
    (hb : 820*B.card ≤ 37*n ∨ (W.card ≤ 3 ∧ 820*B.card ≤ 43*n)) :
    F.card ≤ n.choose 2+1 := by
  classical
  let T := F.filter (fun A => c ∉ A)
  obtain ⟨D,hD,hmin⟩ := exists_min_image T Finset.card
    (show T.Nonempty from ⟨B,mem_filter.mpr ⟨hB,hcB⟩⟩)
  have hd := hmin B (mem_filter.mpr ⟨hB,hcB⟩)
  exact short_core_corner_exclusion hn hF (by decide : 2 ≤ 4) hcore hw hs
    (by omega) (mem_filter.mp hD).1 (mem_filter.mp hD).2 (by omega)
    (fun A ha hm => hmin A (mem_filter.mpr ⟨ha,hm⟩))
    (corner_budget hn (by omega))

#print axioms level_four_corner
#print axioms singleton_three_corner
#print axioms short_core_corner_exclusion

end Erdos272.Nonstarred.Cutoff820
