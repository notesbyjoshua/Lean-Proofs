import Nonstarred.RefinedTailLean.EndpointCount
import Mathlib.Tactic
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds

namespace Erdos272.Nonstarred.Cutoff820

open Finset

private def endpointSlotsAtLeast (span L R : ℕ) : Finset (ℕ × ℕ) :=
  (range (L+1) ×ˢ range (R+1)).filter (fun p => span ≤ p.1+p.2)

private abbrev endpointSlots := endpointSlotsAtLeast 2

private theorem endpointSlots_bound (L R : ℕ) (hsize : 2 ≤ L+R) :
    (endpointSlots L R).card + 3 ≤ (L+R+2)^2/4 := by
  have he (a b : ℕ) : (a+1)*(b+1) ≤ (a+b+2)^2/4 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    nlinarith only [sq_nonneg ((a : ℤ)-b)]
  by_cases hL : L = 0
  · subst L
    have hs : (endpointSlots 0 R).card ≤ R-1 := by
      refine (card_le_card_of_injOn Prod.snd (t := Ico 2 (R+1)) ?_ ?_).trans ?_
      · rintro ⟨i,j⟩ hj
        obtain ⟨hm,hij⟩ := mem_filter.mp hj
        obtain ⟨hi,hj⟩ := mem_product.mp hm
        have hi' := mem_range.mp hi
        have h0 : i = 0 := by omega
        exact mem_Ico.mpr ⟨by simpa [h0] using hij,mem_range.mp hj⟩
      · rintro ⟨i,j⟩ hi ⟨k,l⟩ hk h
        have hi' := mem_range.mp (mem_product.mp (mem_filter.mp hi).1).1
        have hk' := mem_range.mp (mem_product.mp (mem_filter.mp hk).1).1
        change j = l at h
        have hik : i = k := by omega
        simp [hik,h]
      · rw [Nat.card_Ico]
        omega
    have hR : 2 ≤ R := by omega
    refine (Nat.add_le_add_right hs 3).trans ?_
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    have h : R-1+3 = R+2 := by omega
    rw [h,Nat.zero_add,pow_two]
    exact Nat.mul_le_mul_left _ (by omega)
  by_cases hR : R = 0
  · subst R
    have hs : (endpointSlots L 0).card ≤ L-1 := by
      refine (card_le_card_of_injOn Prod.fst (t := Ico 2 (L+1)) ?_ ?_).trans ?_
      · rintro ⟨i,j⟩ hj
        obtain ⟨hm,hij⟩ := mem_filter.mp hj
        obtain ⟨hi,hj⟩ := mem_product.mp hm
        have hj' := mem_range.mp hj
        have h0 : j = 0 := by omega
        exact mem_Ico.mpr ⟨by simpa [h0] using hij,mem_range.mp hi⟩
      · rintro ⟨i,j⟩ hi ⟨k,l⟩ hk h
        have hj' := mem_range.mp (mem_product.mp (mem_filter.mp hi).1).2
        have hl' := mem_range.mp (mem_product.mp (mem_filter.mp hk).1).2
        change i = k at h
        have hjl : j = l := by omega
        simp [h,hjl]
      · rw [Nat.card_Ico]
        omega
    have hL : 2 ≤ L := by omega
    refine (Nat.add_le_add_right hs 3).trans ?_
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    have h : L-1+3 = L+2 := by omega
    rw [h,Nat.add_zero,pow_two]
    exact Nat.mul_le_mul_left _ (by omega)
  let B : Finset (ℕ × ℕ) := {(0,0),(1,0),(0,1)}
  have hB : B ⊆ range (L+1) ×ˢ range (R+1) := by
    intro p hp
    simp only [B,mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> simp [mem_range] <;> omega
  have hdis : Disjoint (endpointSlots L R) B := by
    rw [disjoint_left]
    intro p hp hB
    have h := (mem_filter.mp hp).2
    simp only [B,mem_insert,mem_singleton] at hB
    rcases hB with rfl | rfl | rfl <;> omega
  have hsub : endpointSlots L R ⊆ range (L+1) ×ˢ range (R+1) := filter_subset _ _
  have hc := card_le_card (union_subset hsub hB)
  rw [card_union_of_disjoint hdis,show B.card = 3 by decide,card_product,card_range,card_range] at hc
  exact hc.trans (he L R)

private theorem progression_card {A : Finset ℕ} {a d k : ℕ} (hd : 0 < d)
    (h : ∀ x, x ∈ A ↔ ∃ i < k, x = a+i*d) : A.card = k := by
  have he : (range k).image (fun i => a+i*d) = A := by
    ext x
    simp only [h,mem_image,mem_range]
    exact exists_congr (fun _ => and_congr_right (fun _ => eq_comm))
  rw [← he,card_image_of_injective,card_range]
  intro i j h
  exact (Nat.mul_left_inj hd.ne').mp (Nat.add_left_cancel h)

def genuineStock (n : ℕ) : ℕ :=
  ∑ d ∈ Icc 1 ((n-1)/2), (((n-1)/d+2)^2/4-3)

private theorem fixed_step_endpoint_rectangle {n d span : ℕ} {F S : Finset (Finset ℕ)}
    (hF : Admissible n F) (hSF : S ⊆ F) (hd : 0 < d)
    (hS : ∀ A ∈ S, span+1 ≤ A.card ∧ APWithStep A d) :
    ∃ L R : ℕ, L+R = (n-1)/d ∧ S.card ≤ (endpointSlotsAtLeast span L R).card := by
  classical
  by_cases hn : S.Nonempty
  · have existsRep A : ∃ a k : ℕ, A ∈ S →
        0 < k ∧ ∀ x, x ∈ A ↔ ∃ i < k, x = a+i*d := by
      by_cases hA : A ∈ S
      · obtain ⟨a,k,hk,hr⟩ := (hS A hA).2
        exact ⟨a,k,fun _ => ⟨hk,hr⟩⟩
      · exact ⟨0,0,fun h => (hA h).elim⟩
    choose a k hrep using existsRep
    obtain ⟨D,hD,hmax⟩ := exists_max_image S a hn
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
    have hsize A (hA : A ∈ S) : span+1 ≤ k A := by
      have h := (hS A hA).1
      rwa [progression_card hd (hrep A hA).2] at h
    have hpair A (hA : A ∈ S) : (i A,k A-1-i A) ∈ endpointSlotsAtLeast span L R := by
      have hstart : a A ∈ A := ((hrep A hA).2 _).mpr ⟨0,(hrep A hA).1,by simp⟩
      have hend : a A+(k A-1)*d ∈ A :=
        ((hrep A hA).2 _).mpr ⟨k A-1,by have := hsize A hA; omega,rfl⟩
      have hl := (hF.1.1.1 A (hSF hA) _ hstart).1
      have hr := (hF.1.1.1 A (hSF hA) _ hend).2
      obtain ⟨hic,hic'⟩ := hi A hA
      apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),
        mem_range.mpr (Nat.lt_succ_of_le ?_)⟩,?_⟩
      · change i A ≤ L
        exact (Nat.le_div_iff_mul_le hd).mpr (by omega)
      · change k A-1-i A ≤ R
        apply (Nat.le_div_iff_mul_le hd).mpr
        rw [Nat.sub_mul]
        omega
      · change span ≤ i A + (k A-1-i A)
        have := hsize A hA
        omega
    have hcount : S.card ≤ (endpointSlotsAtLeast span L R).card := by
      apply card_le_card_of_injOn (fun A => (i A,k A-1-i A)) hpair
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
    have hL : L ≤ (n-1)/d := (Nat.le_add_right L R).trans hsum
    have hR : R ≤ (n-1)/d-L := Nat.le_sub_of_add_le (by rwa [Nat.add_comm])
    refine ⟨L,(n-1)/d-L,Nat.add_sub_of_le hL,hcount.trans (card_le_card ?_)⟩
    intro p hp
    obtain ⟨hl,hr⟩ := mem_product.mp (mem_filter.mp hp).1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hl,mem_range.mpr ((mem_range.mp hr).trans_le (Nat.succ_le_succ hR))⟩,
      (mem_filter.mp hp).2⟩
  · exact ⟨0,(n-1)/d,by simp,by simp [not_nonempty_iff_eq_empty.mp hn]⟩

theorem fixed_step_genuine_stock {n d : ℕ} {F S : Finset (Finset ℕ)}
    (hF : Admissible n F) (hSF : S ⊆ F) (hd : 0 < d)
    (hS : ∀ A ∈ S, 3 ≤ A.card ∧ APWithStep A d) :
    S.card ≤ ((n-1)/d+2)^2/4-3 := by
  obtain ⟨L,R,hLR,hcount⟩ := fixed_step_endpoint_rectangle (span := 2) hF hSF hd hS
  by_cases hm : 2 ≤ (n-1)/d
  · have hb := endpointSlots_bound L R (by omega)
    rw [hLR] at hb
    change S.card ≤ (endpointSlots L R).card at hcount
    omega
  · have he : endpointSlots L R = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro p hp
      obtain ⟨hrect,hspan⟩ := mem_filter.mp hp
      obtain ⟨hl,hr⟩ := mem_product.mp hrect
      have := mem_range.mp hl
      have := mem_range.mp hr
      omega
    change S.card ≤ (endpointSlots L R).card at hcount
    rw [he,card_empty] at hcount
    omega

private theorem endpointSlots_balance_step (span a b : ℕ) (h : a+1 ≤ b) :
    (endpointSlotsAtLeast span a b).card ≤ (endpointSlotsAtLeast span (a+1) (b-1)).card := by
  let f : ℕ × ℕ → ℕ × ℕ := fun p =>
    if p.2 = b then (a+1,b-(a+1)+p.1) else p
  apply card_le_card_of_injOn f
  · rintro ⟨i,j⟩ hp
    obtain ⟨hrect,hspan⟩ := mem_filter.mp hp
    obtain ⟨hi,hj⟩ := mem_product.mp hrect
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    by_cases he : j = b
    · subst j
      have hrect : f (i,b) ∈ range (a+1+1) ×ˢ range (b-1+1) := by
        simp only [f,if_pos rfl,mem_product,mem_range]
        constructor <;> omega
      refine mem_filter.mpr ⟨hrect,?_⟩
      change span ≤ (f (i,b)).1+(f (i,b)).2
      simp only [f,if_pos rfl]
      change span ≤ i+b at hspan
      omega
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨by simpa only [f,he,if_false] using
        (show i ∈ range (a+1+1) from mem_range.mpr (by omega)),
        by simpa only [f,he,if_false] using (show j ∈ range (b-1+1) from mem_range.mpr (by omega))⟩,
        by simpa only [f,he,if_false] using hspan⟩
  · rintro ⟨i,j⟩ hp ⟨k,l⟩ hq he
    have hi := mem_range.mp (mem_product.mp (mem_filter.mp hp).1).1
    have hk := mem_range.mp (mem_product.mp (mem_filter.mp hq).1).1
    by_cases hj : j = b <;> by_cases hl : l = b
    · simp only [f,hj,hl,if_true,Prod.mk.injEq] at he
      exact Prod.ext (by omega) (hj.trans hl.symm)
    · simp only [f,hj,hl,if_true,if_false,Prod.mk.injEq] at he
      omega
    · simp only [f,hj,hl,if_true,if_false,Prod.mk.injEq] at he
      omega
    · simpa only [f,hj,hl,if_false] using he

private theorem endpointSlots_swap (span a b : ℕ) :
    (endpointSlotsAtLeast span a b).card = (endpointSlotsAtLeast span b a).card := by
  apply card_bij (fun p _ => p.swap)
  · intro p hp
    obtain ⟨hr,hs⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hr
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha⟩,by change span ≤ p.2+p.1; simpa only [Nat.add_comm] using hs⟩
  · intro p _ q _ h
    exact Prod.swap_injective h
  · intro p hp
    refine ⟨p.swap,?_,by simp⟩
    obtain ⟨hr,hs⟩ := mem_filter.mp hp
    obtain ⟨hb,ha⟩ := mem_product.mp hr
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,by change span ≤ p.2+p.1; simpa only [Nat.add_comm] using hs⟩

private theorem endpointSlots_balanced (span a b : ℕ) :
    (endpointSlotsAtLeast span a b).card ≤
      (endpointSlotsAtLeast span ((a+b)/2) ((a+b+1)/2)).card := by
  have ordered (t x : ℕ) (hx : x ≤ t/2) :
      (endpointSlotsAtLeast span x (t-x)).card ≤
        (endpointSlotsAtLeast span (t/2) ((t+1)/2)).card := by
    induction h : t/2-x generalizing x with
    | zero =>
      have he : x=t/2 := by omega
      rw [he,show t-t/2=(t+1)/2 by omega]
    | succ k ih =>
      have hx' : x+1 ≤ t/2 := by omega
      have hstep := endpointSlots_balance_step span x (t-x) (by omega)
      rw [show t-x-1=t-(x+1) by omega] at hstep
      exact hstep.trans (ih (x+1) hx' (by omega))
  rcases le_total a b with h | h
  · simpa only [Nat.add_sub_cancel_left] using ordered (a+b) a (by omega)
  · rw [endpointSlots_swap span a b]
    simpa only [Nat.add_sub_cancel] using ordered (a+b) b (by omega)

def genuineStockAtLeast (n span : ℕ) : ℕ :=
  ∑ d ∈ Icc 1 ((n-1)/span),
    (endpointSlotsAtLeast span (((n-1)/d)/2) (((n-1)/d+1)/2)).card

theorem genuine_ap_stock_at_least_bound {n span : ℕ} {F S : Finset (Finset ℕ)}
    (hspan : 0 < span) (hF : Admissible n F) (hSF : S ⊆ F)
    (hS : ∀ A ∈ S, span+1 ≤ A.card ∧ NonemptyAP A) :
    S.card ≤ genuineStockAtLeast n span := by
  classical
  have existsStep A : ∃ d : ℕ, A ∈ S →
      d ∈ Icc 1 ((n-1)/span) ∧ APWithStep A d := by
    by_cases hA : A ∈ S
    · obtain ⟨a,d,k,hd,hk,hr⟩ := (hS A hA).2
      have hka := progression_card hd hr
      have hstart := (hF.1.1.1 A (hSF hA) a ((hr a).mpr ⟨0,hk,by simp⟩)).1
      have hend := (hF.1.1.1 A (hSF hA) _ ((hr _).mpr ⟨k-1,by omega,rfl⟩)).2
      have hmul := Nat.mul_le_mul_right d (show span ≤ k-1 by have := (hS A hA).1; omega)
      have hsd : d*span ≤ n-1 := by rw [Nat.mul_comm]; omega
      exact ⟨d,fun _ => ⟨mem_Icc.mpr ⟨hd,(Nat.le_div_iff_mul_le hspan).mpr hsd⟩,a,k,hk,hr⟩⟩
    · exact ⟨0,fun h => (hA h).elim⟩
  choose d hd using existsStep
  have hpartition : S.card = ∑ j ∈ Icc 1 ((n-1)/span), (S.filter (fun A => d A = j)).card := by
    simp only [card_eq_sum_ones]
    exact (sum_fiberwise_of_maps_to (fun A hA => (hd A hA).1) (fun _ => 1)).symm
  rw [genuineStockAtLeast,hpartition]
  apply sum_le_sum
  intro j hj
  obtain ⟨L,R,hLR,hcount⟩ := fixed_step_endpoint_rectangle (span := span) hF
    ((filter_subset _ _).trans hSF) (mem_Icc.mp hj).1 (S := S.filter (fun A => d A = j)) (by
      intro A hA
      obtain ⟨hAS,he⟩ := mem_filter.mp hA
      exact ⟨(hS A hAS).1,he ▸ (hd A hAS).2⟩)
  have hb := (endpointSlots_balanced span L R)
  rw [hLR] at hb
  exact hcount.trans hb

private def shortSpanIncrement (k : ℕ) : ℕ :=
  ([1,2,3,3,4,4,4,3,3,2,2,1,1] : List ℕ)[k-2]?.getD 0

private def shortSpanStock (m : ℕ) : ℕ :=
  ∑ k ∈ Icc 2 14, if k ≤ m then shortSpanIncrement k else 0

private theorem endpoint_stock_nine_saves {m : ℕ} (hm : 2 ≤ m) :
    (endpointSlotsAtLeast 8 (m/2) ((m+1)/2)).card + shortSpanStock m ≤
      (m+2)^2/4-3 := by
  by_cases hb : 14 ≤ m
  · let L := m/2
    let R := (m+1)/2
    let D : Finset (ℕ × ℕ) := (range 8 ×ˢ range 8).filter fun p => p.1+p.2 < 8
    have hD : D.card = 36 := by decide
    have hDsub : D ⊆ range (L+1) ×ˢ range (R+1) := by
      intro p hp
      obtain ⟨hl,hr⟩ := mem_product.mp (mem_filter.mp hp).1
      exact mem_product.mpr
        ⟨mem_range.mpr (by have := mem_range.mp hl; dsimp [L]; omega),
          mem_range.mpr (by have := mem_range.mp hr; dsimp [R]; omega)⟩
    have hd : Disjoint (endpointSlotsAtLeast 8 L R) D := by
      rw [disjoint_left]
      intro p hp hpd
      exact (not_lt_of_ge (mem_filter.mp hp).2) (mem_filter.mp hpd).2
    have hslots : endpointSlotsAtLeast 8 L R ⊆ range (L+1) ×ˢ range (R+1) := filter_subset _ _
    have hc := card_le_card (union_subset hslots hDsub)
    rw [card_union_of_disjoint hd,hD,card_product,card_range,card_range] at hc
    have hLR : L+R = m := by dsimp [L,R]; omega
    have hprod : (L+1)*(R+1) ≤ (m+2)^2/4 := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
      rw [← hLR]
      nlinarith only [sq_nonneg ((L : ℤ)-R)]
    have hshort : shortSpanStock m = 33 := by
      unfold shortSpanStock
      rw [sum_congr rfl (g := fun k => shortSpanIncrement k) (by
        intro k hk
        exact if_pos ((mem_Icc.mp hk).2.trans hb))]
      decide
    rw [hshort]
    change (endpointSlotsAtLeast 8 L R).card + 33 ≤ _
    omega
  · interval_cases m <;> decide

theorem genuine_stock_nine_saving {n : ℕ} (hn : 820 ≤ n) :
    genuineStockAtLeast n 8+5*n ≤ genuineStock n := by
  let N := n-1
  let T := Icc 1 (N/2)
  let Q := Icc 2 14
  let f := fun d => (endpointSlotsAtLeast 8 ((N/d)/2) ((N/d+1)/2)).card
  have hsmall : Icc 1 (N/8) ⊆ T := by
    intro d hd
    have hh := mem_Icc.mp hd
    exact mem_Icc.mpr ⟨hh.1,show d ≤ N/2 by omega⟩
  have hext : genuineStockAtLeast n 8 ≤ ∑ d ∈ T, f d := by
    exact sum_le_sum_of_subset_of_nonneg hsmall (fun _ _ _ => Nat.zero_le _)
  have hstock : (∑ d ∈ T, f d)+(∑ d ∈ T, shortSpanStock (N/d)) ≤ genuineStock n := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro d hd
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hd
    have hspan : 2 ≤ N/d := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    exact endpoint_stock_nine_saves hspan
  have hswap : (∑ d ∈ T, shortSpanStock (N/d)) =
      ∑ k ∈ Q, shortSpanIncrement k*(N/k) := by
    simp only [shortSpanStock]
    rw [sum_comm]
    apply sum_congr rfl
    intro k hk
    obtain ⟨hk₂,_⟩ := mem_Icc.mp hk
    rw [← sum_filter]
    have hfilter : T.filter (fun d => k ≤ N/d) = Icc 1 (N/k) := by
      ext d
      simp only [T,mem_filter,mem_Icc]
      constructor
      · rintro ⟨⟨hd₁,_⟩,hd⟩
        exact ⟨hd₁,(Nat.le_div_iff_mul_le (by omega)).mpr
          (by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).mp hd)⟩
      · rintro ⟨hd₁,hd⟩
        have hm := (Nat.le_div_iff_mul_le (by omega)).mp hd
        have hm' := Nat.mul_le_mul_left d hk₂
        exact ⟨⟨hd₁,by omega⟩,(Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [Nat.mul_comm])⟩
    rw [hfilter,sum_const_nat (fun _ _ => rfl),Nat.card_Icc,Nat.add_sub_cancel,Nat.mul_comm]
  let w := fun k => 1000*shortSpanIncrement k/k
  have hper k (hk : k ∈ Q) :
      w k*N ≤ 1000*(shortSpanIncrement k*(N/k))+1000*shortSpanIncrement k := by
    have hkpos : 0 < k := by have := (mem_Icc.mp hk).1; omega
    have hwk : w k*k ≤ 1000*shortSpanIncrement k := Nat.div_mul_le_self _ _
    have hmod := Nat.mod_lt N hkpos
    have hdiv := Nat.div_add_mod N k
    calc
      w k*N ≤ w k*(k*(N/k)+k) := Nat.mul_le_mul_left _ (by omega)
      _ = (w k*k)*(N/k)+w k*k := by ring
      _ ≤ _ := by
        have hh := Nat.mul_le_mul_right (N/k) hwk
        rw [← Nat.mul_assoc]
        omega
  have hsum := sum_le_sum hper
  rw [← sum_mul, sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  have hw : (∑ k ∈ Q, w k) = 5380 := by decide
  have hc : (∑ k ∈ Q, shortSpanIncrement k) = 33 := by decide
  rw [hw,hc] at hsum
  rw [hswap] at hstock
  have hN : N = n-1 := rfl
  omega

#print axioms genuine_stock_nine_saving
#print axioms genuine_ap_stock_at_least_bound

theorem genuine_ap_stock_bound_with_savings {n : ℕ} {saving : ℕ → ℕ} {F S : Finset (Finset ℕ)}
    (hF : Admissible n F) (hSF : S ⊆ F)
    (hS : ∀ A ∈ S, 3 ≤ A.card ∧ NonemptyAP A)
    (hsave : ∀ d ∈ Icc 1 ((n-1)/2), ∀ T ⊆ S,
      (∀ A ∈ T, 3 ≤ A.card ∧ APWithStep A d) →
      T.card+saving d ≤ ((n-1)/d+2)^2/4-3) :
    S.card + (∑ d ∈ Icc 1 ((n-1)/2), saving d) ≤ genuineStock n := by
  classical
  have existsStep A : ∃ d : ℕ, A ∈ S →
      d ∈ Icc 1 ((n-1)/2) ∧ APWithStep A d := by
    by_cases hA : A ∈ S
    · obtain ⟨a,d,k,hd,hk,hr⟩ := (hS A hA).2
      have hka := progression_card hd hr
      have hstart := (hF.1.1.1 A (hSF hA) a ((hr a).mpr ⟨0,hk,by simp⟩)).1
      have hend := (hF.1.1.1 A (hSF hA) _ ((hr _).mpr ⟨k-1,by omega,rfl⟩)).2
      have hmul := Nat.mul_le_mul_right d (show 2 ≤ k-1 by have := (hS A hA).1; omega)
      exact ⟨d,fun _ => ⟨mem_Icc.mpr ⟨hd,(Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega)⟩,
        a,k,hk,hr⟩⟩
    · exact ⟨0,fun h => (hA h).elim⟩
  choose d hd using existsStep
  have hpartition : S.card = ∑ j ∈ Icc 1 ((n-1)/2), (S.filter (fun A => d A = j)).card := by
    simp only [card_eq_sum_ones]
    exact (sum_fiberwise_of_maps_to (fun A hA => (hd A hA).1) (fun _ => 1)).symm
  rw [genuineStock,hpartition,← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  apply hsave j hj _ (filter_subset _ _)
  intro A hA
  obtain ⟨hAS,he⟩ := mem_filter.mp hA
  exact ⟨(hS A hAS).1,he ▸ (hd A hAS).2⟩

theorem genuine_ap_stock_bound {n : ℕ} {F S : Finset (Finset ℕ)}
    (hF : Admissible n F) (hSF : S ⊆ F)
    (hS : ∀ A ∈ S, 3 ≤ A.card ∧ NonemptyAP A) :
    S.card ≤ genuineStock n := by
  simpa using genuine_ap_stock_bound_with_savings (saving := fun _ => 0) hF hSF hS
    (fun d hd T hTS hT => by
      simpa using fixed_step_genuine_stock hF (hTS.trans hSF) (mem_Icc.mp hd).1 hT)

theorem genuine_stock_log_bound {n : ℕ} (hn : 3 ≤ n) :
    (genuineStock n : ℝ) ≤ (329/800)*(n : ℝ)^2 + n * Real.log (n/2) + 1 := by
  let N := n-1
  let m := N/2
  have hN : (N : ℝ) = n-1 := by dsimp [N]; push_cast [show 1 ≤ n by omega]; rfl
  have hm₁ : 1 ≤ m := by dsimp [m,N]; omega
  have hmR : (m : ℝ) ≤ (n : ℝ)/2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    exact_mod_cast (show m*2 ≤ n by dsimp [m,N]; omega)
  have hlog := Real.log_le_log (show 0 < (m : ℝ) by exact_mod_cast hm₁) hmR
  have hlog0 := Real.log_nonneg (show 1 ≤ (n : ℝ)/2 by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  let T := Icc 1 m
  have hcard : T.card = m := by simp [T,Nat.card_Icc]
  have hterm d (hd : d ∈ T) :
      ((((N/d+2)^2/4-3 : ℕ)) : ℝ) ≤
        (N : ℝ)^2/4 * (1/(d : ℝ)^2) + N*(d : ℝ)⁻¹ - 2 := by
    obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp hd
    have hdiv : 2 ≤ N/d := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by dsimp [m] at hd₂; omega)
    have hq : 3 ≤ (N/d+2)^2/4 := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
      nlinarith
    rw [Nat.cast_sub hq]
    have h₁ : ((((N/d+2)^2/4 : ℕ)) : ℝ) ≤ ((N/d+2 : ℕ) : ℝ)^2/4 := by
      calc
        _ ≤ (((N/d+2)^2 : ℕ) : ℝ)/((4 : ℕ) : ℝ) := Nat.cast_div_le
        _ = _ := by push_cast; rfl
    have h₂ : ((N/d+2 : ℕ) : ℝ) ≤ (N : ℝ)/d+2 := by
      push_cast
      exact add_le_add_right Nat.cast_div_le _
    have h₃ := (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₂ 2)
      (by norm_num : (0 : ℝ) ≤ 4))
    have he : (((N : ℝ)/d+2)^2/4)-3 =
        (N : ℝ)^2/4 * (1/(d : ℝ)^2) + N*(d : ℝ)⁻¹ - 2 := by
      have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      field_simp
      ring
    rw [← he]
    norm_num
    linarith only [h₁,h₃]
  have hsum : (genuineStock n : ℝ) ≤
      (N : ℝ)^2/4 * (∑ d ∈ T, 1/(d : ℝ)^2) +
        N*(∑ d ∈ T, (d : ℝ)⁻¹) - 2*m := by
    rw [genuineStock,Nat.cast_sum]
    refine (sum_le_sum hterm).trans_eq ?_
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul,hcard,mul_comm (m : ℝ) 2]
  have hz := hasSum_zeta_two
  have hzeta : (∑ d ∈ T, 1/(d : ℝ)^2) ≤ Real.pi^2/6 := by
    rw [← hz.tsum_eq]
    exact hz.summable.sum_le_tsum T (fun _ _ => by positivity)
  have hpi : Real.pi^2/6 ≤ (329/200 : ℝ) := by
    have hp := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 2
    linarith only [hp]
  have hh : (∑ d ∈ T, (d : ℝ)⁻¹) ≤ 1+Real.log m := by
    have he : (harmonic m : ℝ) = ∑ d ∈ T, (d : ℝ)⁻¹ := by
      simp only [T,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    rw [← he]
    exact harmonic_le_one_add_log m
  have hq := mul_le_mul_of_nonneg_left (hzeta.trans hpi) (show 0 ≤ (N : ℝ)^2/4 by positivity)
  have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ (N : ℝ) by positivity)
  have hlog' : (N : ℝ) * Real.log m ≤ n*Real.log (n/2) := by
    exact (mul_le_mul_of_nonneg_left hlog (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by rw [hN]; linarith) hlog0)
  have hdiff : (N : ℝ)-2*m ≤ 1 := by
    have h : N ≤ 2*m+1 := by dsimp [m]; omega
    have hr : (N : ℝ) ≤ 2*m+1 := by exact_mod_cast h
    linarith
  have hN2 : (N : ℝ)^2 ≤ (n : ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (by rw [hN]; linarith) 2
  nlinarith only [hsum,hq,hh',hlog',hdiff,hN2]

#print axioms genuine_ap_stock_bound
#print axioms genuine_stock_log_bound

end Erdos272.Nonstarred.Cutoff820
