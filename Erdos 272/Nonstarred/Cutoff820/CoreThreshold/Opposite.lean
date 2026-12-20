import Nonstarred.Cutoff820.CoreThreshold.Corners

namespace Erdos272.Nonstarred.Cutoff820

open Finset

private theorem progression_card {A : Finset ℕ} {a d k : ℕ} (hd : 0 < d)
    (h : ∀ x, x ∈ A ↔ ∃ i < k, x = a+i*d) : A.card = k := by
  have he : (range k).image (fun i => a+i*d) = A := by
    ext x
    simp only [h,mem_image,mem_range]
    exact exists_congr (fun _ => and_congr_right (fun _ => eq_comm))
  rw [← he,card_image_of_injective,card_range]
  intro i j h
  exact (Nat.mul_left_inj hd.ne').mp (Nat.add_left_cancel h)


/-- An off-centre site forces short gaps in three step catalogues. -/
theorem peripheral_step_range {n d u t : ℕ} {F S : Finset (Finset ℕ)}
    (hn : 820 ≤ n) (hd : 1 ≤ d) (hd3 : d ≤ 3)
    (ht : 37 ≤ t) (ht' : t ≤ 50 ∨ (d ≤ 2 ∧ t ≤ 58))
    (hu : u ≤ 17*n/100 ∨ n-17*n/100 < u ∨ u ≤ 150 ∨ n-150 < u)
    (hF : Admissible n F) (hSF : S ⊆ F)
    (hS : ∀ A ∈ S, 3 ≤ A.card ∧ APWithStep A d)
    (hshort : ∀ A ∈ S, A.card < t → u ∈ A) :
    S.card+(t.choose 2-3) ≤ ((n-1)/d+2)^2/4-3 := by
  classical
  let m := (n-1)/d
  have hm : 273 ≤ m := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have hs : t.choose 2 ≤ 1653 := by
    rw [Nat.choose_two_right]
    have := Nat.mul_le_mul (show t ≤ 58 by omega) (show t-1 ≤ 57 by omega)
    omega
  have hs3 : d ≤ 2 ∨ t.choose 2 ≤ 1225 := by
    rcases ht' with h | h
    · right
      rw [Nat.choose_two_right]
      have := Nat.mul_le_mul h (show t-1 ≤ 49 by omega)
      omega
    · exact Or.inl h.1
  have hmin : 3 ≤ t.choose 2 := by
    rw [Nat.choose_two_right]
    have := Nat.mul_le_mul ht (show 36 ≤ t-1 by omega)
    omega
  have htd : t*d ≤ 150 := by
    rcases ht' with h | h
    · exact Nat.mul_le_mul h hd3
    · exact (Nat.mul_le_mul h.2 h.1).trans (by decide)
  by_cases hnS : S.Nonempty
  · have existsRep A : ∃ a k : ℕ, A ∈ S →
        0 < k ∧ ∀ x, x ∈ A ↔ ∃ i < k, x = a+i*d := by
      by_cases hA : A ∈ S
      · obtain ⟨a,k,hk,hr⟩ := (hS A hA).2
        exact ⟨a,k,fun _ => ⟨hk,hr⟩⟩
      · exact ⟨0,0,fun h => (hA h).elim⟩
    choose a k hrep using existsRep
    obtain ⟨D,hD,hmax⟩ := exists_max_image S a hnS
    let c := a D
    have hcD : c ∈ D := ((hrep D hD).2 _).mpr ⟨0,(hrep D hD).1,by simp [c]⟩
    have hc A (hA : A ∈ S) : c ∈ A := by
      by_cases he : A = D
      · exact he.symm ▸ hcD
      obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr (nonemptyAP_ne_empty
        (hF.1.1.2 A (hSF hA) D (hSF hD) he))
      obtain ⟨hxA,hxD⟩ := mem_inter.mp hx
      obtain ⟨i,hi,hxi⟩ := ((hrep A hA).2 _).mp hxA
      obtain ⟨j,_,hxj⟩ := ((hrep D hD).2 _).mp hxD
      have hle : a A ≤ c := hmax A hA
      have hji : j ≤ i := by
        by_contra! hj
        have hmul := Nat.mul_lt_mul_of_pos_right hj hd
        dsimp [c] at hle
        omega
      refine ((hrep A hA).2 _).mpr ⟨i-j,by omega,?_⟩
      rw [Nat.sub_mul]
      dsimp [c]
      omega
    have index A : ∃ i : ℕ, A ∈ S → i < k A ∧ c = a A+i*d := by
      by_cases hA : A ∈ S
      · obtain ⟨i,hi,he⟩ := ((hrep A hA).2 _).mp (hc A hA)
        exact ⟨i,fun _ => ⟨hi,he⟩⟩
      · exact ⟨0,fun h => (hA h).elim⟩
    choose i hi using index
    let L := (c-1)/d
    let R := (n-c)/d
    have hck := hF.1.1.1 D (hSF hD) c hcD
    let V := range (L+1) ×ˢ range (R+1)
    let M := S.image (fun A => (i A,k A-1-i A))
    have hsize A (hA : A ∈ S) : 3 ≤ k A := by
      have h := (hS A hA).1
      rwa [progression_card hd (hrep A hA).2] at h
    have hpair A (hA : A ∈ S) : (i A,k A-1-i A) ∈ V := by
      have hstart : a A ∈ A := ((hrep A hA).2 _).mpr ⟨0,(hrep A hA).1,by simp⟩
      have hend : a A+(k A-1)*d ∈ A :=
        ((hrep A hA).2 _).mpr ⟨k A-1,by have := hsize A hA; omega,rfl⟩
      have hl := (hF.1.1.1 A (hSF hA) _ hstart).1
      have hr := (hF.1.1.1 A (hSF hA) _ hend).2
      obtain ⟨hic,hic'⟩ := hi A hA
      refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),
        mem_range.mpr (Nat.lt_succ_of_le ?_)⟩
      · change i A ≤ L
        exact (Nat.le_div_iff_mul_le hd).mpr (by omega)
      · change k A-1-i A ≤ R
        apply (Nat.le_div_iff_mul_le hd).mpr
        rw [Nat.sub_mul]
        omega
    have hMV : M ⊆ V := by
      intro p hp
      obtain ⟨A,hA,rfl⟩ := mem_image.mp hp
      exact hpair A hA
    have heM : M.card = S.card := by
      apply card_image_of_injOn
      intro A hA B hB he
      have hidx : i A = i B := congrArg Prod.fst he
      have hend : k A-1-i A = k B-1-i B := congrArg Prod.snd he
      obtain ⟨hiA,hcA⟩ := hi A hA
      obtain ⟨hiB,hcB⟩ := hi B hB
      have hk : k A = k B := by omega
      have ha : a A = a B := by rw [hidx] at hcA; omega
      ext x
      rw [(hrep A hA).2,(hrep B hB).2,ha,hk]
    have hsum : L+R ≤ (n-1)/d := by
      apply (Nat.le_div_iff_mul_le hd).mpr
      have hl : L*d ≤ c-1 := Nat.div_mul_le_self _ _
      have hr : R*d ≤ n-c := Nat.div_mul_le_self _ _
      rw [Nat.add_mul]
      omega

    change L+R ≤ m at hsum
    have hv : V.card = (L+1)*(R+1) := by simp [V]
    have hbal : 4*V.card+(L-R)^2 ≤ (m+2)^2 ∧
        4*V.card+(R-L)^2 ≤ (m+2)^2 := by
      rw [hv]
      have hpow := Nat.pow_le_pow_left (Nat.add_le_add_right hsum 2) 2
      have aux (x y : ℕ) (h : x ≤ y) :
          4*((x+1)*(y+1))+(y-x)^2 = (x+y+2)^2 := by
        obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
        rw [Nat.add_sub_cancel_left]
        ring
      rcases le_total L R with h|h
      · have hh := aux L R h
        rw [Nat.sub_eq_zero_of_le h]
        omega
      · have hh := aux R L h
        rw [Nat.mul_comm (R+1),Nat.add_comm R L] at hh
        rw [Nat.sub_eq_zero_of_le h]
        omega
    have hcard := card_le_card hMV
    rw [heM] at hcard
    change S.card+(t.choose 2-3) ≤ (m+2)^2/4-3
    by_cases hmid : 17*n/100+150 ≤ c ∧ c+149+17*n/100 ≤ n ∧ 300 ≤ c ∧ c+299 ≤ n
    · have hL : t ≤ L := (Nat.le_div_iff_mul_le hd).mpr (by omega)
      have hR : t ≤ R := (Nat.le_div_iff_mul_le hd).mpr (by omega)
      let U := (range t).sigma (fun j => range j)
      have huC : U.card = t.choose 2 := by
        simp only [U,card_sigma,card_range,sum_range_id,Nat.choose_two_right]
      have hf : U.card ≤ (V \ M).card := by
        apply card_le_card_of_injOn (fun p => (p.2,p.1-1-p.2))
        · intro p hp
          obtain ⟨hj,hl⟩ := mem_sigma.mp hp
          simp only [mem_range] at hj hl
          refine mem_sdiff.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by dsimp; omega),
            mem_range.mpr (by dsimp; omega)⟩,?_⟩
          intro h
          obtain ⟨A,hA,he⟩ := mem_image.mp h
          obtain ⟨ha,hb⟩ := Prod.mk.inj he
          obtain ⟨hiA,hcA⟩ := hi A hA
          have hlen : k A < t := by omega
          obtain ⟨j,hj',hu'⟩ := ((hrep A hA).2 u).mp (hshort A hA (by
            rwa [progression_card hd (hrep A hA).2]))
          have h₁ := Nat.mul_le_mul_right d (show i A ≤ t by omega)
          have h₂ := Nat.mul_le_mul_right d (show j ≤ t by omega)
          have h₃ := Nat.mul_le_mul_right d (show i A+1 ≤ t by omega)
          have h₄ := Nat.mul_le_mul_right d (show j+1 ≤ t by omega)
          rw [Nat.add_mul,one_mul] at h₃ h₄
          omega
        · rintro ⟨x,y⟩ hp ⟨z,w⟩ hq he
          change (⟨x,y⟩ : Σ _ : ℕ, ℕ) ∈ U at hp
          change (⟨z,w⟩ : Σ _ : ℕ, ℕ) ∈ U at hq
          simp only [U,mem_sigma,mem_range] at hp hq
          change (y,x-1-y) = (w,z-1-w) at he
          obtain ⟨ha,hb⟩ := Prod.mk.inj he
          rw [ha,show x=z by omega]
      have hsplit := card_sdiff_add_card_eq_card hMV
      omega
    · have hl := Nat.div_mul_le_self (c-1) d
      have hr := Nat.div_mul_le_self (n-c) d
      change L*d ≤ c-1 at hl
      change R*d ≤ n-c at hr
      have h₁ : c-1 < L*d+d := by
        have := Nat.mod_lt (c-1) hd
        have he := Nat.div_add_mod (c-1) d
        rw [Nat.mul_comm d] at he
        unfold L
        omega
      have h₂ : n-c < R*d+d := by
        have := Nat.mod_lt (n-c) hd
        have he := Nat.div_add_mod (n-c) d
        rw [Nat.mul_comm d] at he
        unfold R
        omega
      have hgap : 70 ≤ L-R ∨ 70 ≤ R-L := by
        apply Classical.byContradiction
        intro he
        have ha := Nat.mul_le_mul_right d (show L ≤ R+70 by omega)
        have hb := Nat.mul_le_mul_right d (show R ≤ L+70 by omega)
        rw [Nat.add_mul] at ha hb
        omega
      rcases hs3 with he | he
      · have hbig : 82 ≤ L-R ∨ 82 ≤ R-L := by
          apply Classical.byContradiction
          intro hbad
          have ha := Nat.mul_le_mul_right d (show L ≤ R+82 by omega)
          have hb := Nat.mul_le_mul_right d (show R ≤ L+82 by omega)
          rw [Nat.add_mul] at ha hb
          omega
        rcases hbig with h | h <;> have := Nat.pow_le_pow_left h 2 <;> omega
      · rcases hgap with h | h <;> have := Nat.pow_le_pow_left h 2 <;> omega
  · rw [not_nonempty_iff_eq_empty.mp hnS,card_empty]
    have := Nat.pow_le_pow_left (Nat.add_le_add_right hm 2) 2
    change 0+(t.choose 2-3) ≤ (m+2)^2/4-3
    omega

theorem peripheral_step_extended {n d u t : ℕ} {F S : Finset (Finset ℕ)}
    (hn : 820 ≤ n) (hd : 1 ≤ d) (hd3 : d ≤ 3)
    (ht : 37 ≤ t) (ht' : t ≤ 50)
    (hu : u ≤ 17*n/100 ∨ n-17*n/100 < u ∨ u ≤ 150 ∨ n-150 < u)
    (hF : Admissible n F) (hSF : S ⊆ F)
    (hS : ∀ A ∈ S, 3 ≤ A.card ∧ APWithStep A d)
    (hshort : ∀ A ∈ S, A.card < t → u ∈ A) :
    S.card+(t.choose 2-3) ≤ ((n-1)/d+2)^2/4-3 := by
  exact peripheral_step_range hn hd hd3 ht (Or.inl ht') hu hF hSF hS hshort

theorem peripheral_step {n d u t : ℕ} {F S : Finset (Finset ℕ)}
    (hn : 820 ≤ n) (hd : 1 ≤ d) (hd3 : d ≤ 3)
    (ht : 37 ≤ t) (ht' : t ≤ 44)
    (hu : u ≤ 17*n/100 ∨ n-17*n/100 < u)
    (hF : Admissible n F) (hSF : S ⊆ F)
    (hS : ∀ A ∈ S, 3 ≤ A.card ∧ APWithStep A d)
    (hshort : ∀ A ∈ S, A.card < t → u ∈ A) :
    S.card+(t.choose 2-3) ≤ ((n-1)/d+2)^2/4-3 := by
  exact peripheral_step_extended hn hd hd3 ht (by omega) (by omega) hF hSF hS hshort

#print axioms peripheral_step


def CoversBlock (n c l r : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∃ D ∈ F, NonemptyAP D ∧ c ∈ D ∧ Icc (l+1) (n-r) ⊆ D

/-- Any still chargeable pair either uses an extreme site or
joins the two opposite fringes. -/
private theorem opposite_pair_count {n c p t : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F)
    (h₁ : CoversBlock n c p t F) (h₂ : CoversBlock n c t p F) :
    (rootedMembers (crookedMembers F) c).card ≤ 2*p*n+(t-p)^2 := by
  classical
  obtain ⟨D,hD,ha,hcD,hL⟩ := h₁
  obtain ⟨E,hE,hb,hcE,hR⟩ := h₂
  obtain ⟨Q,hQ,hq,hnc⟩ := rooted_crooked_pair_charges (c := c) hF
  let V := Icc 1 n
  let O := Icc 1 p ∪ Ioc (n-p) n
  let L := Ioc p t
  let R := Ioc (n-t) (n-p)
  let pair : ℕ × ℕ → Finset ℕ := fun v => {v.1,v.2}
  have cover : Q ⊆ ((O ×ˢ V) ∪ (L ×ˢ R)).image pair := by
    intro T hT
    obtain ⟨ht,hcard⟩ := mem_powersetCard.mp (hQ hT)
    have hv : T ⊆ V := fun _ h => (mem_erase.mp (ht h)).2
    obtain ⟨x,y,hxy,he⟩ := card_eq_two.mp hcard
    subst T
    have hx := hv (show x ∈ ({x,y} : Finset ℕ) by simp)
    have hy := hv (show y ∈ ({x,y} : Finset ℕ) by simp)
    by_cases hxo : x ∈ O
    · exact mem_image.mpr ⟨(x,y),mem_union_left _ (mem_product.mpr ⟨hxo,hy⟩),rfl⟩
    by_cases hyo : y ∈ O
    · exact mem_image.mpr ⟨(y,x),mem_union_left _ (mem_product.mpr ⟨hyo,hx⟩),pair_comm _ _⟩
    have hl : ¬ (x ∈ Icc (p+1) (n-t) ∧ y ∈ Icc (p+1) (n-t)) := by
      rintro ⟨h,k⟩
      exact hnc _ hT ⟨D,hD,ha,insert_subset_iff.mpr ⟨hcD,insert_subset_iff.mpr
        ⟨hL h,singleton_subset_iff.mpr (hL k)⟩⟩⟩
    have hr : ¬ (x ∈ Icc (t+1) (n-p) ∧ y ∈ Icc (t+1) (n-p)) := by
      rintro ⟨h,k⟩
      exact hnc _ hT ⟨E,hE,hb,insert_subset_iff.mpr ⟨hcE,insert_subset_iff.mpr
        ⟨hR h,singleton_subset_iff.mpr (hR k)⟩⟩⟩
    have hcross : (x ∈ L ∧ y ∈ R) ∨ (y ∈ L ∧ x ∈ R) := by
      simp only [V,L,R,O,mem_union,mem_Icc,mem_Ioc] at hx hy hxo hyo hl hr ⊢
      omega
    rcases hcross with h|h
    · exact mem_image.mpr ⟨(x,y),mem_union_right _ (mem_product.mpr h),rfl⟩
    · exact mem_image.mpr ⟨(y,x),mem_union_right _ (mem_product.mpr h),pair_comm _ _⟩
  have h := (card_le_card cover).trans (card_image_le.trans (card_union_le _ _))
  have ho : O.card ≤ 2*p := by
    have hu := card_union_le (Icc 1 p) (Ioc (n-p) n)
    rw [Nat.card_Icc,Nat.card_Ioc] at hu
    unfold O
    omega
  have ht : R.card ≤ t-p := by unfold R; rw [Nat.card_Ioc]; omega
  rw [hq,card_product,card_product,show V.card = n by simp [V,Nat.card_Icc],
    show L.card = t-p by simp [L,Nat.card_Ioc]] at h
  rw [pow_two]
  exact h.trans (Nat.add_le_add (Nat.mul_le_mul_right n ho) (Nat.mul_le_mul_left _ ht))

theorem common_interval_endpoints {n : ℕ} {F S : Finset (Finset ℕ)}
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

theorem genuine_stock_saves_at_step_one {n cap loss : ℕ}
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


private theorem missing_block {n c l r loss : ℕ} {F S : Finset (Finset ℕ)}
    (hn : 820 ≤ n) (hF : Admissible n F) (hSF : S ⊆ F)
    (hS : ∀ A ∈ S, APWithStep A 1)
    (hl : 100*l ≤ 17*n) (hr : 100*r ≤ 17*n) (hmax : loss ≤ 2829) (harea : loss+3 ≤ (l+1)*(r+1))
    (hc : 17*n/100 < c ∧ c ≤ n-17*n/100) (hmiss : ¬ CoversBlock n c l r F) :
    S.card ≤ (n+1)^2/4-(loss+3) := by
  classical
  by_cases he : S.Nonempty
  · obtain ⟨d,a,b,hab⟩ := common_interval_endpoints hF hSF hS he
    let V := Icc 1 d ×ˢ Icc d n
    let M := S.image (fun A => (a A,b A))
    have hm : M ⊆ V := by
      intro p hp
      obtain ⟨A,hA,rfl⟩ := mem_image.mp hp
      obtain ⟨_,ha,ha',hb,hb'⟩ := hab A hA
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨ha,ha'⟩,mem_Icc.mpr ⟨hb,hb'⟩⟩
    have hcM : M.card = S.card := by
      apply card_image_of_injOn
      intro A hA C hC hg
      have ha : a A = a C := congrArg Prod.fst hg
      have hb : b A = b C := congrArg Prod.snd hg
      exact ((hab A hA).1.trans (by rw [ha,hb])).trans (hab C hC).1.symm
    have hv : V.card = d*(n+1-d) := by simp [V,Nat.card_Icc]
    obtain ⟨A,hA⟩ := he
    obtain ⟨_,_,_,hd,hb⟩ := hab A hA
    have heq : n+1-d+d = n+1 := by omega
    by_cases hmid : l+1 ≤ d ∧ d ≤ n-r
    · let U := Icc 1 (l+1) ×ˢ Icc (n-r) n
      have hU : U ⊆ V \ M := by
        intro p hp
        obtain ⟨h₁,h₂⟩ := mem_product.mp hp
        obtain ⟨h₃,h₄⟩ := mem_Icc.mp h₁
        obtain ⟨h₅,h₆⟩ := mem_Icc.mp h₂
        refine mem_sdiff.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨h₃,by omega⟩,
          mem_Icc.mpr ⟨by omega,h₆⟩⟩,?_⟩
        intro h
        obtain ⟨C,hC,hpair⟩ := mem_image.mp h
        have ha : a C = p.1 := congrArg Prod.fst hpair
        have hb' : b C = p.2 := congrArg Prod.snd hpair
        obtain ⟨z,k,hk,hrep⟩ := hS C hC
        apply hmiss
        refine ⟨C,hSF hC,⟨z,1,k,by decide,hk,hrep⟩,?_,?_⟩
        · rw [(hab C hC).1,mem_Icc]
          omega
        · intro x hx
          rw [(hab C hC).1,mem_Icc]
          obtain ⟨_,_⟩ := mem_Icc.mp hx
          omega
      have hu := card_le_card hU
      have hv' := card_sdiff_add_card_eq_card hm
      rw [hcM,hv] at hv'
      unfold U at hu
      rw [card_product,Nat.card_Icc,Nat.card_Icc,Nat.add_sub_cancel,
        show n+1-(n-r) = r+1 by omega] at hu
      have hz := four_mul_le_sq_add d (n+1-d)
      rw [Nat.mul_assoc,Nat.add_comm d (n+1-d),heq] at hz
      omega
    · have hh := card_le_card hm
      rw [hcM,hv] at hh
      have hs : S.card ≤ (n/5)*(n+1) := by
        by_cases h : d ≤ n/5
        · exact hh.trans (Nat.mul_le_mul h (Nat.sub_le _ _))
        · rw [Nat.mul_comm d] at hh
          exact hh.trans (Nat.mul_le_mul (by omega) (by omega))
      have h1 := Nat.mul_le_mul_right (n+1) (show 5*(n/5) ≤ n by omega)
      have h2 := Nat.mul_le_mul_right n hn
      have h3 : 4*(S.card+(loss+3)) ≤ (n+1)^2 := by linarith only [hs,h1,h2,hn,hmax]
      omega
  · simp [not_nonempty_iff_eq_empty.mp he]


theorem two_blocks {n c p t q : ℕ} {F : Finset (Finset ℕ)}
    (hn : 820 ≤ n) (hF : Admissible n F)
    (hshort : ∀ A ∈ F, A.card < 37 → c ∈ A)
    (hmode : (q ≤ 5 ∧ 1000*(2*p*n+(t-p)^2) ≤ 69*n*n) ∨
      (q ≤ 9 ∧ 1000*(2*p*n+(t-p)^2) ≤ 60*n*n))
    (havoid : ∀ Y ⊆ crookedMembers F, (∀ A ∈ Y, c ∉ A) → 6*Y.card ≤ q*(11*n))
    (h₁ : CoversBlock n c p t F) (h₂ : CoversBlock n c t p F) :
    F.card ≤ n.choose 2+1 := by
  classical
  have hpair : ∀ A ∈ F, A.card = 2 → c ∈ A := fun A hA h => hshort A hA (by omega)
  obtain ⟨B,hBF,hcB⟩ := hF.2 c
  let K := crookedMembers F
  let X := rootedMembers K c
  let Y := K \ X
  let P := (F \ K).filter (fun A => 3 ≤ A.card)
  let J := (F \ K).filter (fun A => ¬ 3 ≤ A.card)
  have hKF : K ⊆ F := filter_subset _ _
  have hXK : X ⊆ K := filter_subset _ _
  have hYK : Y ⊆ K := sdiff_subset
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
  have hx : X.card ≤ 2*p*n+(t-p)^2 := opposite_pair_count hF h₁ h₂
  have hsum : (F.card : ℝ) ≤ (genuineStock n : ℝ)+n+X.card+Y.card := by
    exact_mod_cast (show F.card ≤ genuineStock n+n+X.card+Y.card by omega)
  have hnR : (820 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog := mul_le_mul_of_nonneg_right (log_half_at_820 hn) (show (0 : ℝ) ≤ n by positivity)
  have hR : 2*(F.card : ℝ) ≤ (n : ℝ)*((n : ℝ)-1)+2 := by
    have hsq := mul_le_mul_of_nonneg_right hnR (show (0 : ℝ) ≤ n by positivity)
    rcases hmode with ⟨hq,hx'⟩ | ⟨hq,hx'⟩
    · have hy : 6*(Y.card : ℝ) ≤ 5*(11*n) := by exact_mod_cast hyN.trans (Nat.mul_le_mul_right _ hq)
      have hz : 1000*(X.card : ℝ) ≤ 69*(n : ℝ)*n := by
        exact_mod_cast (Nat.mul_le_mul_left 1000 hx).trans hx'
      linarith only [hsum,hlog,sharp_stock_bound hn,hsq,hy,hz]
    · have hy : 6*(Y.card : ℝ) ≤ 9*(11*n) := by exact_mod_cast hyN.trans (Nat.mul_le_mul_right _ hq)
      have hz : 1000*(X.card : ℝ) ≤ 60*(n : ℝ)*n := by
        exact_mod_cast (Nat.mul_le_mul_left 1000 hx).trans hx'
      linarith only [hsum,hlog,sharp_stock_bound hn,hsq,hy,hz]
  rw [← Nat.cast_one (R := ℝ),← Nat.cast_sub (show 1 ≤ n by omega)] at hR
  have hNat : 2*F.card ≤ n*(n-1)+2 := by exact_mod_cast hR
  rw [Nat.choose_two_right]
  omega


theorem edge_stock_loss {n c z loss : ℕ} {F P : Finset (Finset ℕ)}
    (hn : 820 ≤ n) (hF : Admissible n F) (hz : 37 ≤ z) (hz' : z ≤ 50)
    (hu : c ≤ 17*n/100 ∨ n-17*n/100 < c ∨ c ≤ 150 ∨ n-150 < c)
    (hsave : loss ≤ 3*(z.choose 2-3))
    (hshort : ∀ A ∈ F, A.card < z → c ∈ A)
    (hPF : P ⊆ F) (hP : ∀ A ∈ P, 3 ≤ A.card ∧ NonemptyAP A) :
    P.card+loss ≤ genuineStock n := by
  let D := Icc 1 ((n-1)/2)
  have h := genuine_ap_stock_bound_with_savings
    (saving := fun d => if d ≤ 3 then z.choose 2-3 else 0) hF hPF hP (by
      intro d hd T hT ht
      by_cases he : d ≤ 3
      · simp only [if_pos he]
        exact peripheral_step_extended hn (mem_Icc.mp hd).1 he hz hz' hu hF (hT.trans hPF) ht
          (fun A ha => hshort A (hPF (hT ha)))
      · simpa only [if_neg he,Nat.add_zero] using
          fixed_step_genuine_stock hF (hT.trans hPF) (mem_Icc.mp hd).1 ht)
  have hd : ({1,2,3} : Finset ℕ) ⊆ D := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hsum : 3*(z.choose 2-3) ≤ ∑ d ∈ D, (if d ≤ 3 then z.choose 2-3 else 0 : ℕ) := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hd (fun _ _ _ => Nat.zero_le _))
    norm_num
    omega
  exact (Nat.add_le_add_left (hsave.trans hsum) _).trans h

theorem counterexample_stock_loss {n c p t q z loss : ℕ} {F P : Finset (Finset ℕ)}
    (hn : 820 ≤ n) (hF : Admissible n F) (hlarge : n.choose 2+1 < F.card)
    (hp : 100*p ≤ 17*n) (htP : 100*t ≤ 17*n) (hz : 37 ≤ z) (hz' : z ≤ 44)
    (hmax : loss ≤ 2829) (harea : loss+3 ≤ (p+1)*(t+1))
    (hsave : loss ≤ 3*(z.choose 2-3))
    (hmode : (q ≤ 5 ∧ 1000*(2*p*n+(t-p)^2) ≤ 69*n*n) ∨
      (q ≤ 9 ∧ 1000*(2*p*n+(t-p)^2) ≤ 60*n*n))
    (hshort : ∀ A ∈ F, A.card < z → c ∈ A)
    (havoid : ∀ Y ⊆ crookedMembers F, (∀ A ∈ Y, c ∉ A) → 6*Y.card ≤ q*(11*n))
    (hPF : P ⊆ F) (hP : ∀ A ∈ P, 3 ≤ A.card ∧ NonemptyAP A) :
    P.card+loss ≤ genuineStock n := by
  by_cases hu : c ≤ 17*n/100 ∨ n-17*n/100 < c
  · exact edge_stock_loss hn hF hz (by omega) (by omega) hsave hshort hPF hP
  · have hc : 17*n/100 < c ∧ c ≤ n-17*n/100 := by omega
    have hsq := Nat.pow_le_pow_left (show 821 ≤ n+1 by omega) 2
    refine genuine_stock_saves_at_step_one (cap := (n+1)^2/4-(loss+3))
      (by omega) hF hPF hP ?_ (by omega)
    intro T hT ht
    by_cases h₁ : CoversBlock n c p t F
    · have h₂ : ¬ CoversBlock n c t p F :=
        fun hh => not_le_of_gt hlarge (two_blocks hn hF (fun A ha hs => hshort A ha (by omega)) hmode havoid h₁ hh)
      exact missing_block hn hF (hT.trans hPF) ht htP hp hmax
        (by rw [Nat.mul_comm]; exact harea) hc h₂
    · exact missing_block hn hF (hT.trans hPF) ht hp htP hmax harea hc h₁


theorem contact_subset_at_cost {cost n c k r : ℕ} {F : Finset (Finset ℕ)}
    {W H : Finset ℕ} (hF : Admissible n F)
    (hcost : ∀ {x y : ℕ} {S : Finset (Finset ℕ)}, S ⊆ crookedMembers F →
      x ≠ y → (∀ A ∈ S, x ∈ A ∧ y ∈ A) → 6*S.card ≤ cost)
    (hH : shortCore n F k = H) (hc : c ∈ H)
    (hw : W ∈ F) (hs : W.card ≤ k) (hr : shortCore n F r ⊆ {c}) :
    ∀ Y ⊆ crookedMembers F, (∀ A ∈ Y, c ∉ A) →
      6*Y.card ≤ ((H.card-1)*(if c ∈ shortCore n F r then r-1 else r)+(W.card-H.card)*(k-H.card))*cost := by
  classical
  have hsub (A : Finset ℕ) (hA : A ∈ F) (ha : A.card ≤ k) : H ⊆ A :=
    fun x hx => (mem_shortCore.mp (show x ∈ shortCore n F k by rwa [hH])).2 A hA ha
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
  choose D hD' using data
  have hD x hx := And.intro (hD' x hx).1 (hD' x hx).2.1
  have hqD := sum_le_sum (s := H.erase c) (fun x hx => (hD' x hx).2.2)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_erase_of_mem hc] at hqD
  intro Y hY ha
  let T := Y.filter (fun A => (A ∩ H).Nonempty)
  let R := Y \ T
  have hT : T ⊆ Y := filter_subset _ _
  have hR : R ⊆ Y := sdiff_subset
  have hRF := hR.trans (hY.trans (filter_subset _ _))
  have ht := leaf_pairs_at_cost (Y := T) (W := H) (c := c) hF hcost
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
  have hr := outside_pairs_at_cost (Y := R) (Z := H) (W := W) hF hcost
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
  exact Nat.add_le_add (ht.trans (Nat.mul_le_mul_right _ hqD)) (hr.trans (Nat.mul_le_mul_right _ hq))


theorem contact_at_cost {cost n c k r : ℕ} {F : Finset (Finset ℕ)}
    {W H : Finset ℕ} (hF : Admissible n F)
    (hcost : ∀ {x y : ℕ} {S : Finset (Finset ℕ)}, S ⊆ crookedMembers F →
      x ≠ y → (∀ A ∈ S, x ∈ A ∧ y ∈ A) → 6*S.card ≤ cost)
    (hH : shortCore n F k = H) (hc : c ∈ H)
    (hw : W ∈ F) (hs : W.card ≤ k) (hr : shortCore n F r = {c}) :
    ∀ Y ⊆ crookedMembers F, (∀ A ∈ Y, c ∉ A) →
      6*Y.card ≤ ((H.card-1)*(r-1)+(W.card-H.card)*(k-H.card))*cost := by
  have he : c ∈ shortCore n F r := by simp [hr]
  simpa only [if_pos he] using contact_subset_at_cost (r := r) hF hcost hH hc hw hs (by rw [hr])

private theorem contact_limit {n c k r : ℕ} {F : Finset (Finset ℕ)}
    {W H : Finset ℕ} (hn : 820 ≤ n) (hF : Admissible n F)
    (hH : shortCore n F k = H) (hc : c ∈ H)
    (hw : W ∈ F) (hs : W.card ≤ k) (hr : shortCore n F r = {c}) :
    ∀ Y ⊆ crookedMembers F, (∀ A ∈ Y, c ∉ A) →
      6*Y.card ≤ ((H.card-1)*(r-1)+(W.card-H.card)*(k-H.card))*(11*n) := by
  exact contact_at_cost hF (fun h => crooked_fixed_pair_scaled hn hF h) hH hc hw hs hr

private theorem new_budget {n a loss : ℕ} (hn : 820 ≤ n)
    (ha : ((a ≤ 341100 ∨ 820*a ≤ 322300*n) ∧ loss = 1952) ∨
      ((a ≤ 346500 ∨ 820*a ≤ 328000*n) ∧ loss = 2737)) :
    a*n ≤ coreAllowance n*n+6000*loss := by
  unfold coreAllowance
  split
  · by_cases hsmall : n < 860
    · have hbase := Nat.mul_le_mul_right n (le_max_left 327500 (501*n-102720))
      by_cases h : a ≤ 327500
      · exact (Nat.mul_le_mul_right n h).trans (hbase.trans (Nat.le_add_right _ _))
      rcases ha with ⟨ha,rfl⟩ | ⟨ha,rfl⟩
      · have h₁ : a ≤ 341100 := by omega
        linarith only [Nat.mul_le_mul_right n h₁,hbase,show n ≤ 859 by omega]
      · have h₁ : a ≤ 346500 := by omega
        linarith only [Nat.mul_le_mul_right n h₁,hbase,show n ≤ 859 by omega]
    · refine le_trans ?_ (Nat.add_le_add_right
        (Nat.mul_le_mul_right n (le_max_right 327500 (501*n-102720))) _)
      rw [Nat.sub_mul]
      have ht : a*n+102720*n ≤ 501*n*n+6000*loss := by
        have hquad : 1720*n ≤ n*n+860*860 := by
          linarith only [two_mul_le_add_sq n 860]
        have hn' : 860 ≤ n := by omega
        rcases ha with ⟨ha,rfl⟩ | ⟨ha,rfl⟩ <;> rcases ha with ha | ha <;>
          linarith only [Nat.mul_le_mul_right n ha,hquad,hn']
      omega
  · have : a ≤ 433*n-27600 := by omega
    exact (Nat.mul_le_mul_right n this).trans (Nat.le_add_right _ _)

private theorem base_allowance (n : ℕ) : 327500 ≤ coreAllowance n := by
  unfold coreAllowance
  split
  · exact le_max_left _ _
  · omega

private theorem short_row_allowance {n q b : ℕ} (hq : q ≤ 9)
    (hb : b < 37 ∨ (q ≤ 5 ∧ b < 44)) :
    5670*b+11000*q ≤ coreAllowance n :=
  le_trans (by omega) (base_allowance n)

theorem exclusion_at_cost_plus {cost n k c r q : ℕ} {F : Finset (Finset ℕ)}
    {W B H : Finset ℕ} (hn : 820 ≤ n) (hF : Admissible n F)
    (hk : 2 ≤ k) (hH : shortCore n F k = H) (hc : c ∈ H)
    (hw : W ∈ F) (hs : W.card ≤ k) (hr : shortCore n F r = {c})
    (hB : B ∈ F) (hcB : c ∉ B)
    (hq : (H.card-1)*(r-1)+(W.card-H.card)*(k-H.card) ≤ q) (hq9 : q ≤ 9)
    (hcost : ∀ {x y : ℕ} {S : Finset (Finset ℕ)}, S ⊆ crookedMembers F →
      x ≠ y → (∀ A ∈ S, x ∈ A ∧ y ∈ A) → 6*S.card ≤ cost)
    (hsize : 10*B.card ≤ n)
    (hbudget : 5670*B.card*n+1000*(q*cost) ≤ coreAllowance n*n+6000*1952 ∨
      (q ≤ 5 ∧ 5670*B.card*n+1000*(q*cost) ≤ coreAllowance n*n+6000*2829)) :
    F.card ≤ n.choose 2+1 := by
  have hy' Y hY ha := (contact_at_cost hF hcost hH hc hw hs hr Y hY ha).trans
    (Nat.mul_le_mul_right _ hq)
  have hcg := mem_shortCore.mp (show c ∈ shortCore n F k by rwa [hH])
  have hp : ∀ A ∈ F, A.card = 2 → c ∈ A := fun A ha he => hcg.2 A ha (by omega)
  have hy Y hY ha := (contact_limit hn hF hH hc hw hs hr Y hY ha).trans
    (Nat.mul_le_mul_right _ hq)
  by_contra! hlarge
  have hshort : ∀ A ∈ F, A.card < 37 ∨ (q ≤ 5 ∧ A.card < 44) → c ∈ A := by
    intro A hA hlen
    by_contra he
    apply not_le_of_gt hlarge
    refine weighted_core_count (loss := 0) hn hF hcg.1 hp hA he (by omega) hy
      (fun P hPF hP => by simpa using genuine_ap_stock_bound hF hPF hP) ?_
    rw [Nat.mul_zero,Nat.add_zero]
    apply Nat.mul_le_mul_right
    exact short_row_allowance hq9 hlen
  apply not_le_of_gt hlarge
  rcases hbudget with hb | ⟨hq5,hb⟩
  · have harea := Nat.mul_le_mul (show 17 ≤ n/50+1 by omega) (show 115 ≤ 7*n/50+1 by omega)
    have hcost : 1000*(2*(n/50)*n+(7*n/50-n/50)^2) ≤ 60*n*n := by
      have hu := Nat.mul_le_mul_right n (show 50*(n/50) ≤ n by omega)
      have hs := Nat.pow_le_pow_left (show 50*(7*n/50-n/50) ≤ 7*n by omega) 2
      linarith only [hu,hs,Nat.zero_le (n*n)]
    exact weighted_count_at_cost hn hF hcg.1 hp hB hcB hsize hy'
      (fun _ hP ha => counterexample_stock_loss (z := 37) (loss := 1952) (p := n/50)
        (t := 7*n/50) hn hF hlarge (by omega) (by omega) le_rfl (by decide)
        (by decide) harea (by decide) (Or.inr ⟨hq9,hcost⟩)
        (fun A hA h => hshort A hA (Or.inl h)) hy hP ha)
      hb
  · have hcst : 1000*(2*20*n+(134-20 : ℕ)^2) ≤ 69*n*n := by
      linarith only [Nat.mul_le_mul_right n hn,hn]
    exact weighted_count_at_cost hn hF hcg.1 hp hB hcB hsize hy'
      (fun _ hP ha => counterexample_stock_loss (z := 44) (loss := 2829) (p := 20)
        (t := 134) hn hF hlarge (by omega) (by omega) (by decide)
        le_rfl le_rfl (by decide) (by decide) (Or.inl ⟨hq5,hcst⟩)
        (fun A hA h => hshort A hA (Or.inr ⟨hq5,h⟩)) hy hP ha)
      hb

theorem exclusion_at_cost {cost n k c r q : ℕ} {F : Finset (Finset ℕ)}
    {W B H : Finset ℕ} (hn : 820 ≤ n) (hF : Admissible n F)
    (hk : 2 ≤ k) (hH : shortCore n F k = H) (hc : c ∈ H)
    (hw : W ∈ F) (hs : W.card ≤ k) (hr : shortCore n F r = {c})
    (hB : B ∈ F) (hcB : c ∉ B)
    (hq : (H.card-1)*(r-1)+(W.card-H.card)*(k-H.card) ≤ q) (hq9 : q ≤ 9)
    (hcost : ∀ {x y : ℕ} {S : Finset (Finset ℕ)}, S ⊆ crookedMembers F →
      x ≠ y → (∀ A ∈ S, x ∈ A ∧ y ∈ A) → 6*S.card ≤ cost)
    (hsize : 10*B.card ≤ n)
    (hbudget : 5670*B.card*n+1000*(q*cost) ≤ coreAllowance n*n+6000*1952 ∨
      (q ≤ 5 ∧ 5670*B.card*n+1000*(q*cost) ≤ coreAllowance n*n+6000*2737)) :
    F.card ≤ n.choose 2+1 := by
  exact exclusion_at_cost_plus hn hF hk hH hc hw hs hr hB hcB hq hq9 hcost hsize
    (hbudget.imp_right fun h => ⟨h.1,le_trans h.2 (Nat.add_le_add_left (by decide) _)⟩)

#print axioms edge_stock_loss
#print axioms exclusion_at_cost_plus

/-- A common estimate for singleton cores and cores shrinking across levels. -/
theorem uniform_contact_exclusion {n k c r q : ℕ} {F : Finset (Finset ℕ)}
    {W B H : Finset ℕ} (hn : 820 ≤ n) (hF : Admissible n F)
    (hk : 2 ≤ k) (hH : shortCore n F k = H) (hc : c ∈ H)
    (hw : W ∈ F) (hs : W.card ≤ k) (hr : shortCore n F r = {c})
    (hB : B ∈ F) (hcB : c ∉ B)
    (hq : (H.card-1)*(r-1)+(W.card-H.card)*(k-H.card) ≤ q) (hq9 : q ≤ 9)
    (hbudget : ((5670*B.card+11000*q) ≤ 341100 ∨ 820*(5670*B.card+11000*q) ≤ 322300*n) ∨
      (q ≤ 5 ∧ ((5670*B.card+11000*q) ≤ 346500 ∨ 820*(5670*B.card+11000*q) ≤ 328000*n))) :
    F.card ≤ n.choose 2+1 := by
  refine exclusion_at_cost (cost := 11*n) hn hF hk hH hc hw hs hr hB hcB hq hq9
    (fun h => crooked_fixed_pair_scaled hn hF h) (by omega) ?_
  rcases hbudget with hb | ⟨hq5,hb⟩
  · left
    linarith only [new_budget (loss := 1952) hn (Or.inl ⟨hb,rfl⟩)]
  · refine Or.inr ⟨hq5,?_⟩
    linarith only [new_budget (loss := 2737) hn (Or.inr ⟨hb,rfl⟩)]

#print axioms exclusion_at_cost

theorem singleton_three_53 {n c : ℕ} {F : Finset (Finset ℕ)} {B : Finset ℕ}
    (hn : 820 ≤ n) (hF : Admissible n F) (hcore : shortCore n F 3 = {c})
    (hB : B ∈ F) (hcB : c ∉ B) (hb : B.card ≤ 53 ∨ 820*B.card ≤ 50*n) :
    F.card ≤ n.choose 2+1 := by
  obtain ⟨W,hw,hs⟩ := exists_small_row_at_first_contact (n := n) (F := F)
    (r := 3) (by omega) (by simp [hcore])
  refine uniform_contact_exclusion (q := 4) hn hF (by decide : 2 ≤ 3)
    hcore (mem_singleton_self c) hw hs hcore hB hcB ?_ (by decide) (by omega)
  rw [card_singleton]
  omega

theorem shared_three_nine {n c r : ℕ} {F : Finset (Finset ℕ)} {B : Finset ℕ}
    (hn : 820 ≤ n) (hF : Admissible n F) (hh : (shortCore n F 3).card = 2)
    (h3 : 3 ≤ r) (hr : shortCore n F r = {c}) (hr9 : r ≤ 9)
    (hB : B ∈ F) (hcB : c ∉ B)
    (hb : ((5670*B.card+11000*r) ≤ 341100 ∨ 820*(5670*B.card+11000*r) ≤ 322300*n) ∨
      (r ≤ 5 ∧ ((5670*B.card+11000*r) ≤ 346500 ∨ 820*(5670*B.card+11000*r) ≤ 328000*n))) :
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
  refine uniform_contact_exclusion hn hF (by decide : 2 ≤ 3) rfl hc hw hs hr hB hcB ?_ hr9 hb
  rw [hh]
  omega

theorem singleton_four_42 {n c : ℕ} {F : Finset (Finset ℕ)} {B : Finset ℕ}
    (hn : 820 ≤ n) (hF : Admissible n F) (hcore : shortCore n F 4 = {c})
    (hB : B ∈ F) (hcB : c ∉ B) (hb : B.card ≤ 42 ∨ 820*B.card ≤ 39*n) :
    F.card ≤ n.choose 2+1 := by
  obtain ⟨W,hw,hs⟩ := exists_small_row_at_first_contact (n := n) (F := F)
    (r := 4) (by omega) (by simp [hcore])
  refine uniform_contact_exclusion (q := 9) hn hF (by decide : 2 ≤ 4)
    hcore (mem_singleton_self c) hw hs hcore hB hcB ?_ (by decide) (by omega)
  rw [card_singleton]
  omega

private theorem pair_minimum {r s w : ℕ} (hw : w ≤ 3) (hrs : r ≤ s)
    (h : 327500 < 5670*s+11000*((2-1)*(if r < s then r-1 else r)+(w-2)*(3-2))) :
    19 ≤ s := by
  split at h <;> omega

/-- Both possible nontrivial shared cores of a family containing a short row.
The first collapse may go directly to the empty core. -/
theorem shared_three_thresholds {n : ℕ} {F : Finset (Finset ℕ)}
    (hn : 820 ≤ n) (hF : Admissible n F) (hlarge : n.choose 2+1 < F.card)
    (hh : (shortCore n F 3).card = 2 ∨ (shortCore n F 3).card = 3) :
    ∃ r s : ℕ, 3 < r ∧ r ≤ s ∧ (shortCore n F r).card ≤ 1 ∧
      (∀ j < r, 1 < (shortCore n F j).card) ∧ shortCore n F s = ∅ ∧
      (shortCore n F (s-1)).Nonempty ∧
      ((shortCore n F 3).card = 2 → 19 ≤ s ∧ (r ≤ 4 → 54 ≤ s) ∧
        (r ≤ 5 → 52 ≤ s) ∧ (r ≤ 6 → 49 ≤ s) ∧ (r ≤ 7 → 47 ≤ s) ∧
        (r ≤ 8 → 45 ≤ s) ∧ (r ≤ 9 → 43 ≤ s)) ∧
      ((shortCore n F 3).card = 3 → 13 ≤ s ∧ (r ≤ 4 → 49 ≤ s) ∧
        (r ≤ 5 → 45 ≤ s)) := by
  have hex : ∃ A ∈ F, A.card ≤ 3 := by
    by_contra! h
    have he : shortCore n F 3 = Icc 1 n := by
      ext x
      exact ⟨fun hx => (mem_shortCore.mp hx).1,fun hx =>
        mem_shortCore.mpr ⟨hx,fun A hA ha => (not_lt_of_ge ha (h A hA)).elim⟩⟩
    rw [he,Nat.card_Icc,Nat.add_sub_cancel] at hh
    omega
  obtain ⟨W,hw,hsw⟩ := hex
  obtain ⟨r,s,c,hrs,hs6,_,hr,hfirst,hs,hc,⟨B,hB,hcB,hsize⟩,hm,_,hbound⟩ :=
    counterexample_two_level_restrictions hn hF hlarge
  have hr3 : 3 < r := by
    by_contra! h
    have := (card_le_card (shortCore_antitone (n := n) (F := F) h)).trans hr
    omega
  have single (hlt : r < s) : shortCore n F r = {c} := by
    have hx := shortCore_antitone (by omega : r ≤ s-1) hc
    exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hx) (by simpa using hr)).symm
  refine ⟨r,s,hr3,hrs,hr,hfirst,hs,⟨c,hc⟩,?_,?_⟩
  · intro h2
    have h := hbound 3 (by decide) (by omega) W hw hsw
    simp only [h2] at h
    have hl := pair_minimum hsw hrs (lt_of_le_of_lt (base_allowance n) h)
    clear h
    by_cases h9 : r ≤ 9
    · have hno := mt (shared_three_nine hn hF h2 hr3.le (single (by omega)) h9 hB hcB)
        (not_le_of_gt hlarge)
      omega
    · omega
  · intro h3
    have hl := (hm W hw).trans_le (Nat.mul_le_mul_right s hsw)
    by_cases h5 : r ≤ 5
    · have hc3 := shortCore_antitone (by omega : 3 ≤ s-1) hc
      have hq : ((shortCore n F 3).card-1)*(r-1)+
          (W.card-(shortCore n F 3).card)*(3-(shortCore n F 3).card) ≤ 2*(r-1) := by
        rw [h3]
        omega
      have hno := mt (uniform_contact_exclusion hn hF (by decide : 2 ≤ 3) rfl hc3 hw hsw
        (single (by omega)) hB hcB hq (by omega)) (not_le_of_gt hlarge)
      omega
    · omega

#print axioms shared_three_thresholds
#print axioms counterexample_stock_loss
#print axioms uniform_contact_exclusion
#print axioms singleton_three_53
#print axioms shared_three_nine
#print axioms singleton_four_42
end Erdos272.Nonstarred.Cutoff820
