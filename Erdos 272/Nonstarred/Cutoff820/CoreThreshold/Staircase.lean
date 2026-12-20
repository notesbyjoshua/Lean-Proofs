import Nonstarred.Cutoff820.CoreThreshold.Opposite
namespace Erdos272.Nonstarred.Cutoff820
open Finset

private def band (n b t : ℕ) (U : Finset (ℕ × ℕ)) :=
  U.filter fun x => b ≤ max (x.1-1) (n-x.2) ∧ max (x.1-1) (n-x.2) ≤ t

private theorem band_bound {n p b t : ℕ} {U : Finset (ℕ × ℕ)}
    (hp : p ≤ t) (ht : t ≤ n)
    (h : (∀ i ≤ p, ∀ j ≤ t, (i+1,n-j) ∈ U) ∨
      (∀ i ≤ p, ∀ j ≤ t, (j+1,n-i) ∈ U)) :
    (p+1)*(t+1-b) ≤ (band n b t U).card := by
  rw [← Nat.card_Icc,← card_range (p+1),← card_product]
  rcases h with h | h
  · apply card_le_card_of_injOn (fun x : ℕ × ℕ => (x.1+1,n-x.2))
    · rintro ⟨i,j⟩ hx
      simp only [mem_product,mem_range,mem_Icc] at hx
      refine mem_filter.mpr ⟨h i (by omega) j (by omega),?_⟩
      try dsimp
      omega
    · rintro ⟨i,j⟩ hx ⟨k,l⟩ hy he
      change (i,j) ∈ range (p+1) ×ˢ Icc b t at hx
      change (k,l) ∈ range (p+1) ×ˢ Icc b t at hy
      simp only [mem_product,mem_range,mem_Icc,Prod.mk.injEq] at hx hy he ⊢
      omega
  · apply card_le_card_of_injOn (fun x : ℕ × ℕ => (x.2+1,n-x.1))
    · rintro ⟨i,j⟩ hx
      simp only [mem_product,mem_range,mem_Icc] at hx
      refine mem_filter.mpr ⟨h i (by omega) j (by omega),?_⟩
      try dsimp
      omega
    · rintro ⟨i,j⟩ hx ⟨k,l⟩ hy he
      change (i,j) ∈ range (p+1) ×ˢ Icc b t at hx
      change (k,l) ∈ range (p+1) ×ˢ Icc b t at hy
      simp only [mem_product,mem_range,mem_Icc,Prod.mk.injEq] at hx hy he ⊢
      omega

private theorem bands_total {n : ℕ} {U : Finset (ℕ × ℕ)}
    (h1 : 612 ≤ (band n 117 150 U).card)
    (h2 : 1056 ≤ (band n 73 116 U).card)
    (h3 : 2044 ≤ (band n 0 72 U).card) : 3712 ≤ U.card := by
  have hd {a b c d : ℕ} (h : b < c) : Disjoint (band n a b U) (band n c d U) := by
    exact disjoint_left.mpr fun _ hx hy =>
      (not_lt_of_ge ((mem_filter.mp hy).2.1.trans (mem_filter.mp hx).2.2)) h
  have hs : band n 0 72 U ∪ band n 73 116 U ∪ band n 117 150 U ⊆ U :=
    union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  have hh := card_le_card hs
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd (by decide),hd (by decide)⟩),
    card_union_of_disjoint (hd (by decide))] at hh
  omega

private theorem staircase_cap {n c : ℕ} {F S : Finset (Finset ℕ)}
    (hn : 820 ≤ n) (hF : Admissible n F) (hSF : S ⊆ F)
    (hS : ∀ A ∈ S, APWithStep A 1) (hc : 150 < c ∧ c ≤ n-150)
    (hmiss : ∀ p t : ℕ, 1000*(2*p*n+(t-p)^2) ≤ 69*n*n →
      ¬ CoversBlock n c p t F ∨ ¬ CoversBlock n c t p F) :
    S.card ≤ (n+1)^2/4-3712 := by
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
    by_cases hmid : 151 ≤ d ∧ d ≤ n-150
    · have miss {l r : ℕ} (hl : l ≤ 150) (hr : r ≤ 150)
          (h : ¬ CoversBlock n c l r F) (i : ℕ) (hi : i ≤ l) (j : ℕ) (hj : j ≤ r) :
          (i+1,n-j) ∈ V \ M := by
        refine mem_sdiff.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
          mem_Icc.mpr ⟨by omega,by omega⟩⟩,?_⟩
        intro hm'
        obtain ⟨C,hC,hpair⟩ := mem_image.mp hm'
        obtain ⟨ha,hb'⟩ := Prod.mk.inj hpair
        obtain ⟨z,k,hk,hrep⟩ := hS C hC
        apply h
        refine ⟨C,hSF hC,⟨z,1,k,by decide,hk,hrep⟩,?_,?_⟩
        · rw [(hab C hC).1,mem_Icc]
          omega
        · intro x hx
          rw [(hab C hC).1,mem_Icc]
          obtain ⟨_,_⟩ := mem_Icc.mp hx
          omega
      have strip (p b t : ℕ) (hp : p ≤ t) (ht : t ≤ 150)
          (hcost : 1000*(2*p*n+(t-p)^2) ≤ 69*n*n) :
          (p+1)*(t+1-b) ≤ (band n b t (V \ M)).card := by
        refine band_bound hp (by omega) ?_
        rcases hmiss p t hcost with h | h
        · exact Or.inl (miss (hp.trans ht) ht h)
        · exact Or.inr (fun i hi j hj => miss ht (hp.trans ht) h j hj i hi)
      have hsq := Nat.mul_le_mul_right n hn
      have hu : 3712 ≤ (V \ M).card :=
        bands_total (strip 17 117 150 (by decide) le_rfl (by linarith only [hsq,hn]))
          (strip 23 73 116 (by decide) (by decide) (by linarith only [hsq,hn]))
          (strip 27 0 72 (by decide) (by decide) (by linarith only [hsq,hn]))
      have hv' := card_sdiff_add_card_eq_card hm
      rw [hcM,hv] at hv'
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
      have h3 : 4*(S.card+(3712)) ≤ (n+1)^2 := by linarith only [hs,h1,h2,hn]
      omega
  · simp [not_nonempty_iff_eq_empty.mp he]


theorem staircase_loss {n c q : ℕ} {F P : Finset (Finset ℕ)}
    (hn : 820 ≤ n) (hF : Admissible n F) (hlarge : n.choose 2+1 < F.card)
    (hq : q ≤ 5) (hc : 150 < c ∧ c ≤ n-150)
    (hshort : ∀ A ∈ F, A.card < 37 → c ∈ A)
    (havoid : ∀ Y ⊆ crookedMembers F, (∀ A ∈ Y, c ∉ A) → 6*Y.card ≤ q*(11*n))
    (hPF : P ⊆ F) (hP : ∀ A ∈ P, 3 ≤ A.card ∧ NonemptyAP A) :
    P.card+3709 ≤ genuineStock n := by
  have hsq := Nat.pow_le_pow_left (show 821 ≤ n+1 by omega) 2
  refine genuine_stock_saves_at_step_one (cap := (n+1)^2/4-3712)
    (by omega) hF hPF hP ?_ (by omega)
  intro S hS ha
  refine staircase_cap hn hF (hS.trans hPF) ha hc ?_
  intro p t hcost
  by_cases h : CoversBlock n c p t F
  · exact Or.inr fun h' => not_le_of_gt hlarge (two_blocks hn hF hshort
      (Or.inl ⟨hq,hcost⟩) havoid h h')
  · exact Or.inl h

theorem edge_loss_58 {n c : ℕ} {F P : Finset (Finset ℕ)}
    (hn : 820 ≤ n) (hF : Admissible n F)
    (hu : c ≤ 150 ∨ n-150 < c)
    (hshort : ∀ A ∈ F, A.card < 58 → c ∈ A)
    (hPF : P ⊆ F) (hP : ∀ A ∈ P, 3 ≤ A.card ∧ NonemptyAP A) :
    P.card+4522 ≤ genuineStock n := by
  let D := Icc 1 ((n-1)/2)
  let save := fun d : ℕ => if d ≤ 2 then 1650 else if d = 3 then 1222 else 0
  have h := genuine_ap_stock_bound_with_savings (saving := save) hF hPF hP (by
    intro d hd T hT ht
    by_cases he : d ≤ 2
    · unfold save
      rw [if_pos he]
      exact peripheral_step_range (t := 58) hn (mem_Icc.mp hd).1 (by omega)
        (by decide) (Or.inr ⟨he,le_rfl⟩) (Or.inr (Or.inr hu)) hF (hT.trans hPF) ht
        (fun A ha => hshort A (hPF (hT ha)))
    by_cases h3 : d = 3
    · unfold save
      rw [if_neg he,if_pos h3]
      exact peripheral_step_extended (t := 50) hn (mem_Icc.mp hd).1 (by omega)
        (by decide) le_rfl (Or.inr (Or.inr hu)) hF (hT.trans hPF) ht
        (fun A ha h => hshort A (hPF (hT ha)) (by omega))
    · simpa only [save,if_neg he,if_neg h3,Nat.add_zero] using
        fixed_step_genuine_stock hF (hT.trans hPF) (mem_Icc.mp hd).1 ht)
  have hd : ({1,2,3} : Finset ℕ) ⊆ D := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hsum : 4522 ≤ ∑ d ∈ D, save d := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hd (fun _ _ _ => Nat.zero_le _))
    norm_num [save]
  exact (Nat.add_le_add_left hsum _).trans h

#print axioms edge_loss_58
#print axioms staircase_loss
end Erdos272.Nonstarred.Cutoff820
