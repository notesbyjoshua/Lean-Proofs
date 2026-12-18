import Nonstarred.Cutoff820.GenuineStock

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

private theorem interval_clamp_stock {n l r cap : ℕ} {F S : Finset (Finset ℕ)}
    {B : Finset ℕ} (hF : Admissible n F) (hSF : S ⊆ F) (hB : B ∈ F)
    (hBr : B ⊆ Icc l r) (hcap : ∀ c ∈ Icc l r, c*(n+1-c) ≤ cap)
    (hS : ∀ A ∈ S, APWithStep A 1) : S.card ≤ cap := by
  classical
  by_cases hne : S.Nonempty
  · obtain ⟨d,a,b,hab⟩ := common_interval_endpoints hF hSF hS hne
    let c := max l (min d r)
    have hBr' : l ≤ r := by
      obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr (hF.1.2 B hB)
      exact (mem_Icc.mp (hBr hx)).1.trans (mem_Icc.mp (hBr hx)).2
    have hc : c ∈ Icc l r := mem_Icc.mpr ⟨le_max_left _ _,max_le hBr' (min_le_right _ _)⟩
    have hcentre' A (hA : A ∈ S) : c ∈ A := by
      obtain ⟨x,hxA,hxB⟩ : ∃ x, x ∈ A ∧ x ∈ B := by
        by_cases h : A = B
        · obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr (hF.1.2 B hB)
          exact ⟨x,by rwa [h],hx⟩
        · obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr
            (nonemptyAP_ne_empty (hF.1.1.2 A (hSF hA) B hB h))
          exact ⟨x,mem_inter.mp hx⟩
      rw [(hab A hA).1] at hxA ⊢
      obtain ⟨hl,hr⟩ := mem_Icc.mp (hBr hxB)
      obtain ⟨ha,hb⟩ := mem_Icc.mp hxA
      obtain ⟨_,_,hleft,hright,_⟩ := hab A hA
      exact mem_Icc.mpr
        ⟨(le_min hleft (ha.trans hr)).trans (le_max_right _ _),
          max_le (hl.trans hb) ((min_le_left _ _).trans hright)⟩
    have hbound : S.card ≤ ((Icc 1 c) ×ˢ (Icc c n)).card := by
      apply card_le_card_of_injOn (fun A => (a A,b A))
      · intro A hA
        obtain ⟨he,hl,_,_,hr⟩ := hab A hA
        have hcA := hcentre' A hA
        rw [he] at hcA
        exact mem_product.mpr
          ⟨mem_Icc.mpr ⟨hl,(mem_Icc.mp hcA).1⟩, mem_Icc.mpr ⟨(mem_Icc.mp hcA).2,hr⟩⟩
      · intro A hA C hC he
        have ha : a A = a C := congrArg Prod.fst he
        have hb : b A = b C := congrArg Prod.snd he
        exact ((hab A hA).1.trans (by rw [ha,hb])).trans (hab C hC).1.symm
    rw [card_product,Nat.card_Icc,Nat.card_Icc,Nat.add_sub_cancel] at hbound
    exact hbound.trans (hcap _ hc)
  · simp [not_nonempty_iff_eq_empty.mp hne]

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

/-- An omitter enclosed near either end of the board removes unit-step stock.
The other steps retain their balanced stock bounds. -/
theorem genuine_stock_saves_from_enclosed_member {n l r cap loss : ℕ}
    {F S : Finset (Finset ℕ)} {B : Finset ℕ} (hn : 3 ≤ n) (hF : Admissible n F)
    (hSF : S ⊆ F) (hS : ∀ A ∈ S, 3 ≤ A.card ∧ NonemptyAP A)
    (hB : B ∈ F) (hBr : B ⊆ Icc l r) (hcap : ∀ c ∈ Icc l r, c*(n+1-c) ≤ cap)
    (hloss : cap+loss ≤ (n+1)^2/4-3) :
    S.card+loss ≤ genuineStock n := by
  exact genuine_stock_saves_at_step_one hn hF hSF hS
    (fun _ hTS hT => interval_clamp_stock hF (hTS.trans hSF) hB hBr hcap hT) hloss

theorem initial_enclosure_capacity {n r c : ℕ} (hr : 2*r ≤ n+1) (hc : c ∈ Icc 1 r) :
    c*(n+1-c) ≤ r*(n+1-r) := by
  have hc' := (mem_Icc.mp hc).2
  have hle : (c : ℤ) ≤ r := by exact_mod_cast hc'
  have hn₁ : c ≤ n+1 := by omega
  have hn₂ : r ≤ n+1 := by omega
  have hprod := mul_nonneg (show (0 : ℤ) ≤ r-c by omega)
    (show (0 : ℤ) ≤ n+1-r-c by omega)
  apply Int.ofNat_le.mp
  push_cast [Nat.cast_sub hn₁,Nat.cast_sub hn₂]
  nlinarith only [hprod]

private theorem outer_third_stock_margin {n : ℕ} (hn : 820 ≤ n) :
    (n/3)*(n+1-n/3)+n^2/40 ≤ (n+1)^2/4-3 := by
  let r := n/3
  have hr : 3*r ≤ n := by dsimp [r]; omega
  have hr' : r ≤ n+1 := by omega
  show r*(n+1-r)+n^2/40 ≤ (n+1)^2/4-3
  have hl : r*(n+1-r)+n^2/40 ≤ (n+1)^2/4-3 := by
    have hnr : (820 : ℤ) ≤ n := by exact_mod_cast hn
    have hrr : 3*(r : ℤ) ≤ n := by exact_mod_cast hr
    have hR : (r : ℤ) ≤ n+1 := by exact_mod_cast hr'
    have hq : (40 : ℤ)*((n^2/40 : ℕ) : ℤ) ≤ (n : ℤ)^2 := by
      exact_mod_cast (show 40*(n^2/40) ≤ n^2 by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _)
    have haux := mul_nonneg (show (0 : ℤ) ≤ 2*n-6*r by omega)
      (show (0 : ℤ) ≤ 4*n+6-6*r by omega)
    have hnq := mul_nonneg (show 0 ≤ (n : ℤ) by positivity)
      (show 0 ≤ (n : ℤ)-820 by omega)
    have hi : (4 : ℤ)*((r : ℤ)*(n+1-r)+((n^2/40 : ℕ) : ℤ)+3) ≤ ((n : ℤ)+1)^2 := by
      nlinarith only [haux,hnr,hq,hnq]
    have hi' : 4*(r*(n+1-r)+n^2/40+3) ≤ (n+1)^2 := by
      exact_mod_cast (by simpa only [Nat.cast_sub hr',Nat.cast_add,Nat.cast_one,
        Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] using hi :
          ((4*(r*(n+1-r)+n^2/40+3) : ℕ) : ℤ) ≤ (((n+1)^2 : ℕ) : ℤ))
    have hdiv : r*(n+1-r)+n^2/40+3 ≤ (n+1)^2/4 :=
      (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr (by simpa only [Nat.mul_comm 4] using hi')
    omega
  exact hl

/-- Enclosure in either outer third gives a uniform saving in the interval stock. -/
theorem genuine_stock_saves_outer_third {n : ℕ} {F S : Finset (Finset ℕ)}
    {B : Finset ℕ} (hn : 820 ≤ n) (hF : Admissible n F) (hSF : S ⊆ F)
    (hS : ∀ A ∈ S, 3 ≤ A.card ∧ NonemptyAP A) (hB : B ∈ F)
    (hBr : B ⊆ Icc 1 (n/3) ∨ B ⊆ Icc (n+1-n/3) n) :
    S.card+n^2/40 ≤ genuineStock n := by
  let r := n/3
  have hl := outer_third_stock_margin hn
  rcases hBr with hb | hb
  · exact genuine_stock_saves_from_enclosed_member (by omega) hF hSF hS hB hb
      (fun _ hc => initial_enclosure_capacity (by omega) hc) hl
  · refine genuine_stock_saves_from_enclosed_member (by omega) hF hSF hS hB hb ?_ hl
    intro c hc
    have hc' := mem_Icc.mp hc
    have hreflect : n+1-c ∈ Icc 1 r := mem_Icc.mpr ⟨by omega,by omega⟩
    have hcap := initial_enclosure_capacity (n := n) (by omega) hreflect
    rw [show n+1-(n+1-c)=c by omega, Nat.mul_comm (n+1-c)] at hcap
    exact hcap

/-- A common interval point inside the hole can be counted using two endpoint rectangles. -/
private theorem interval_stock_avoiding_symmetric_hole {n l : ℕ} {F S : Finset (Finset ℕ)}
    {B : Finset ℕ} (hl : 2*l ≤ n+1) (hF : Admissible n F) (hSF : S ⊆ F)
    (hS : ∀ A ∈ S, APWithStep A 1) (hB : B ∈ F)
    (hBhole : ∀ x ∈ B, x ≤ l ∨ n+1-l ≤ x) :
    S.card ≤ l*(n+1-l) := by
  classical
  by_cases hne : S.Nonempty
  · obtain ⟨c,a,b,hab⟩ := common_interval_endpoints hF hSF hS hne
    obtain ⟨A,hA⟩ := hne
    obtain ⟨_,ha,hac,hcb,hb⟩ := hab A hA
    have hc : 1 ≤ c ∧ c ≤ n := ⟨ha.trans hac,hcb.trans hb⟩
    have hinj : Set.InjOn (fun A => (a A,b A)) (↑S : Set (Finset ℕ)) := by
      intro A hA C hC he
      have ha : a A = a C := congrArg Prod.fst he
      have hb : b A = b C := congrArg Prod.snd he
      exact ((hab A hA).1.trans (by rw [ha,hb])).trans (hab C hC).1.symm
    let r := n+1-l
    have hstock : S.card ≤ c*(n+1-c) := by
      have h := card_le_card_of_injOn (fun A => (a A,b A))
        (t := Icc 1 c ×ˢ Icc c n) (by
          intro A hA
          obtain ⟨_,ha,hac,hcb,hb⟩ := hab A hA
          exact mem_product.mpr ⟨mem_Icc.mpr ⟨ha,hac⟩,mem_Icc.mpr ⟨hcb,hb⟩⟩) hinj
      rwa [card_product,Nat.card_Icc,Nat.card_Icc,Nat.add_sub_cancel] at h
    by_cases hcl : c ≤ l
    · exact hstock.trans (initial_enclosure_capacity hl (mem_Icc.mpr ⟨hc.1,hcl⟩))
    by_cases hrc : r ≤ c
    · have hrefl : n+1-c ∈ Icc 1 l := mem_Icc.mpr ⟨by omega,by dsimp [r] at hrc; omega⟩
      have h := initial_enclosure_capacity hl hrefl
      rw [show n+1-(n+1-c)=c by omega,Nat.mul_comm (n+1-c)] at h
      exact hstock.trans h
    let L := Icc 1 l ×ˢ Icc c n
    let R := Ioc l c ×ˢ Icc r n
    have hcap : S.card ≤ (L ∪ R).card := by
      apply card_le_card_of_injOn (fun A => (a A,b A)) ?_ hinj
      intro C hC
      obtain ⟨he,ha,hac,hcb,hb⟩ := hab C hC
      by_cases hal : a C ≤ l
      · exact mem_union_left _ (mem_product.mpr ⟨mem_Icc.mpr ⟨ha,hal⟩,mem_Icc.mpr ⟨hcb,hb⟩⟩)
      · obtain ⟨x,hxC,hxB⟩ : ∃ x, x ∈ C ∧ x ∈ B := by
          by_cases h : C = B
          · obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr (hF.1.2 B hB)
            exact ⟨x,by rwa [h],hx⟩
          · obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr
              (nonemptyAP_ne_empty (hF.1.1.2 C (hSF hC) B hB h))
            exact ⟨x,mem_inter.mp hx⟩
        rw [he] at hxC
        have hx := mem_Icc.mp hxC
        have hrx : r ≤ x := (hBhole x hxB).resolve_left (by omega)
        exact mem_union_right _ (mem_product.mpr
          ⟨mem_Ioc.mpr ⟨lt_of_not_ge hal,hac⟩,mem_Icc.mpr ⟨hrx.trans hx.2,hb⟩⟩)
    have h := hcap.trans (card_union_le L R)
    dsimp [L,R] at h
    rw [card_product,card_product,Nat.card_Icc,Nat.card_Icc,Nat.card_Icc,
      Nat.add_sub_cancel,Nat.card_Ioc] at h
    have hR : n+1-r = l := by dsimp [r]; omega
    rw [hR,Nat.mul_comm (c-l) l,← Nat.mul_add] at h
    rwa [show n+1-c+(c-l)=n+1-l by omega] at h
  · simp [not_nonempty_iff_eq_empty.mp hne]

/-- A member can pay for genuine stock loss while occupying both outer thirds. -/
theorem genuine_stock_saves_middle_third_hole {n : ℕ} {F S : Finset (Finset ℕ)}
    {B : Finset ℕ} (hn : 820 ≤ n) (hF : Admissible n F) (hSF : S ⊆ F)
    (hS : ∀ A ∈ S, 3 ≤ A.card ∧ NonemptyAP A) (hB : B ∈ F)
    (hBhole : ∀ x ∈ B, x ≤ n/3 ∨ n+1-n/3 ≤ x) :
    S.card+n^2/40 ≤ genuineStock n := by
  exact genuine_stock_saves_at_step_one (by omega) hF hSF hS
    (fun _ hTS hT => interval_stock_avoiding_symmetric_hole (by omega) hF (hTS.trans hSF)
      hT hB hBhole) (outer_third_stock_margin hn)

#print axioms genuine_stock_saves_from_enclosed_member
#print axioms genuine_stock_saves_middle_third_hole

end Erdos272.Nonstarred.Cutoff820
