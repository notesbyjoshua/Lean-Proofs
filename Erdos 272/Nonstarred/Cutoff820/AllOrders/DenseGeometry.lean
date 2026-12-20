import Nonstarred.Cutoff820.AllOrders.DensePrice
import Nonstarred.Cutoff820.AllOrders.PositiveWings
import Nonstarred.Cutoff820.AllOrders.EnclosureArea

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset Primitive
open scoped Classical

variable {n c Z : ℕ} {F : Finset (Finset ℕ)} {W : Finset ℕ}

/-- Four times the smaller of the area bound and the wing correction. -/
def loss4 (n c Z s : ℕ) :=
  min (2*((n-c-s)^2 - (Z-s)^2 - (n-c-Z-s)^2)) ((n-1-s-(c-1))^2)

theorem outside_lower (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hp : Pivot F (c+Z)) (hz : c+Z ≤ n) (hw : W ∈ F) (ho : c ∉ W)
    (hs : ∀ A ∈ F, c ∉ A → W.card ≤ A.card) :
    2*(n-1-W.card)^2 ≤ 4*(outsideQ n c F).card + 2*(n-1) + loss4 n c Z W.card := by
  have h₁ := positive_wings hF hc hp hw ho
  have h₂ := enclosure_area hp hz hs
  have h₃ := omitted_square hF hc hw ho
  have hq : positiveQ n c F ⊆ enclosures F (noncentralGround n c) c := filter_subset _ _
  have h₄ := card_sdiff_add_card_eq_card (hq.trans (enclosure_missing hF))
  dsimp only at h₁ h₃
  unfold outsideQ loss4
  omega

/-- Second estimate at the first pitch column. The nonunit progression
stock is left as its actual cardinality. The odd case retains 72% of V. -/
theorem geometric86 (hn : 820 ≤ n) (hF : Admissible n F)
    (hp : Pivot F (c+Z)) (hz : c+Z ≤ n) (hc : c ∈ shortCore n F 3)
    (hd : n-1 < (shortRows F).card) (hw : W ∈ F) (ho : c ∉ W)
    (hs : ∀ A ∈ F, c ∉ A → W.card ≤ A.card) (odd : Bool)
    (hodd : odd = true → ∃ T ∈ F, ∀ x ∈ T, ¬ 2 ∣ gapSize c x) :
    400*F.card + 400*(c-1) + 28*(n-1-W.card)^2 +
      (if odd then 36*(n-1)^2 else 0) ≤
    400*(n.choose 2+1) + 400*(spacedOff F c).card + 400*(3*n-5) +
      508*(n-1) + 56*(3*(n-1)/4) + 14*loss4 n c Z W.card +
      (if odd then 18*(n-c)^2 + 288*(n-1) else 0) := by
  have hb := (mem_shortCore.mp hc).1
  have h₁ := outside_lower hF hb hp hz hw ho hs
  cases odd with
  | false =>
    have h := dense86 (E := ∅) hn hF hp hc hd (Or.inl rfl)
    rw [card_empty] at h
    simp only [Bool.false_eq_true,if_false]
    omega
  | true =>
    obtain ⟨T,ht,ho'⟩ := hodd rfl
    have h := dense86 (E := (outsideQ n c F).filter (EvenPair c)) hn hF hp hc hd
      (Or.inr ⟨⟨T,ht,ho'⟩,rfl⟩)
    have h₂ := even_stock hn hb hF ht ho'
    dsimp only at h₂
    unfold outsideQ at h h₁
    simp only [if_true]
    omega

#print axioms outside_lower
#print axioms geometric86

set_option maxHeartbeats 900000
variable {s : ℕ}

private theorem step2_rep (hn : 820 ≤ n) (hF : Admissible n F)
    (hs : 3*(n-1) ≤ 8*s) (hmin : ∀ A ∈ F, c ∉ A → s ≤ A.card)
    {A : Finset ℕ} (ha : A ∈ spacedOff F c) :
    ∃ a k : ℕ, 1 ≤ a ∧ s ≤ k ∧ a+2*(k-1) ≤ n ∧
      ∀ t, t ∈ A ↔ ∃ i < k, t = a+i*2 := by
  obtain ⟨ha,hc,⟨a,d,k,hd,hk,h⟩,hi⟩ := mem_filter.mp ha
  have he : A = (range k).image (fun i => a+i*d) := by
    ext t
    simp only [h,mem_image,mem_range]
    exact exists_congr fun _ => and_congr_right fun _ => eq_comm
  have hl : s ≤ k := (hmin _ ha hc).trans (by rw [he]; exact card_image_le.trans_eq (card_range k))
  have hx := (hF.1.1.1 _ ha _ ((h _).mpr ⟨0,hk,rfl⟩)).1
  have hy := (hF.1.1.1 _ ha _ ((h _).mpr ⟨k-1,by omega,rfl⟩)).2
  have hd' : d = 2 := by
    by_cases h1 : d = 1
    · subst d
      exfalso
      apply hi
      refine ⟨a,a+(k-1),?_⟩
      ext t
      rw [mem_Icc,h]
      constructor
      · intro ht
        exact ⟨t-a,by omega,by omega⟩
      · rintro ⟨j,hj,rfl⟩
        omega
    by_contra hne
    have := Nat.mul_le_mul_left (k-1) (by omega : 3 ≤ d)
    omega
  subst d
  exact ⟨a,k,by omega,hl,by omega,h⟩

/-- A step-two progression is encoded by the half-index of its start and
that index plus one plus its excess length. Intersection fixes the parity. -/
theorem spaced_stock (hn : 820 ≤ n) (hF : Admissible n F)
    (hs : 3*(n-1) ≤ 8*s) (hmin : ∀ A ∈ F, c ∉ A → s ≤ A.card) :
    8*(spacedOff F c).card ≤ (n-1+6-2*s)^2 := by
  let S := spacedOff F c
  have rep (A : Finset ℕ) : ∃ a k : ℕ, A ∈ S → 1 ≤ a ∧ s ≤ k ∧ a+2*(k-1) ≤ n ∧
      ∀ t, t ∈ A ↔ ∃ i < k, t = a+i*2 := by
    by_cases ha : A ∈ S
    · obtain ⟨a,k,h⟩ := step2_rep hn hF hs hmin ha
      exact ⟨a,k,fun _ => h⟩
    · exact ⟨0,0,fun h => (ha h).elim⟩
  choose a k hr using rep
  let u := fun A => (a A-1)/2
  let v := fun A => u A+(k A-s)+1
  let b := (n-1+6-2*s)/2
  have hS : S.card ≤ ((range b).powersetCard 2).card := by
    apply card_le_card_of_injOn (fun A => ({u A,v A} : Finset ℕ))
    · intro A ha
      obtain ⟨h₁,h₂,h₃,_⟩ := hr A ha
      have hv : u A < v A := by unfold v; omega
      refine mem_powersetCard.mpr ⟨?_,card_pair hv.ne⟩
      simp only [insert_subset_iff,singleton_subset_iff,mem_range]
      unfold v u b
      omega
    · intro A ha B hb eq
      change ({u A,v A} : Finset ℕ) = {u B,v B} at eq
      have h₁ : u A ∈ ({u B,v B} : Finset ℕ) := by rw [← eq]; simp
      have h₂ : u B ∈ ({u A,v A} : Finset ℕ) := by rw [eq]; simp
      have h₃ : v A ∈ ({u B,v B} : Finset ℕ) := by rw [← eq]; simp
      simp only [mem_insert,mem_singleton] at h₁ h₂ h₃
      obtain ⟨hx,hsx,_,hrx⟩ := hr A ha
      obtain ⟨hy,hsy,_,hry⟩ := hr B hb
      obtain ⟨t,ht⟩ := admissible_members_meet hF (mem_filter.mp ha).1 (mem_filter.mp hb).1
      obtain ⟨i,_,hei⟩ := (hrx t).mp (mem_inter.mp ht).1
      obtain ⟨j,_,hej⟩ := (hry t).mp (mem_inter.mp ht).2
      unfold v u at h₁ h₂ h₃
      have hea : a A = a B := by omega
      have hek : k A = k B := by omega
      ext x
      rw [hrx,hry,hea,hek]
  rw [card_powersetCard,card_range] at hS
  have hchoose : 2*b.choose 2 + b = b^2 := by
    have aux (m : ℕ) : 2*m.choose 2 + m = m^2 := by
      induction m with
      | zero => decide
      | succ m ih =>
        rw [Nat.choose_succ_succ' m 1,Nat.choose_one_right,show (1:ℕ)+1 = 2 from rfl]
        nlinarith
    exact aux b
  have hb : 2*b ≤ n-1+6-2*s := by unfold b; omega
  change 8*S.card ≤ _
  nlinarith only [hS,hchoose,Nat.pow_le_pow_left hb 2,Nat.zero_le b]

private theorem step2_numeric {N s P : ℕ} (hn : 819 ≤ N)
    (hl : 3*N ≤ 8*s) (hu : 1000*s ≤ 502*N) (hp : 8*P ≤ (N+6-2*s)^2) :
    400*P + 1750*N < 14*(N-s)^2 := by
  have h : (400:ℤ)*P + 1750*N < 14*((N:ℤ)-s)^2 := by
    have h₁ : (8:ℤ)*P ≤ ((N:ℤ)+6-2*s)^2 := by
      by_cases h : 2*s ≤ N+6
      · have hh : (8 : ℤ)*P ≤ ↑((N+6-2*s)^2 : ℕ) := by exact_mod_cast hp
        push_cast [Nat.cast_sub h] at hh
        exact hh
      · rw [Nat.sub_eq_zero_of_le (by omega : N+6 ≤ 2*s)] at hp
        have : P = 0 := by norm_num at hp; omega
        rw [this]
        simpa using sq_nonneg ((N:ℤ)+6-2*s)
    have h₂ := mul_nonneg (show (0:ℤ) ≤ 8*s-3*N by omega)
      (show (0:ℤ) ≤ 818*N-1488*s+9600 by omega)
    have h₃ := mul_nonneg (show (0:ℤ) ≤ (N:ℤ)-819 by omega) (show (0:ℤ) ≤ N by omega)
    have h₄ : (819:ℤ) ≤ N := by omega
    nlinarith only [h₁,h₂,h₃,h₄]
  have he : (↑(N-s) : ℤ) = N-(s:ℤ) := Int.ofNat_sub (by omega)
  rw [← he] at h
  exact_mod_cast h

theorem oriented_step_two (hn : 820 ≤ n) (hF : Admissible n F)
    (hp : Pivot F (c+Z)) (hc : c ∈ Icc 1 n) (hd : n-1 < (shortRows F).card)
    (hs : 3*(n-1) ≤ 8*s) (hu : 1000*s ≤ 502*(n-1))
    (hmin : ∀ A ∈ F, c ∉ A → s ≤ A.card)
    (hw : W ∈ F) (ho : c ∉ W) (he : W.card = s) :
    F.card < n.choose 2+1 := by
  have hcore : c ∈ shortCore n F 3 := mem_shortCore.mpr ⟨hc,fun A ha h => by
    by_contra h'
    have := hmin A ha h'
    omega⟩
  have h₁ := dense86 (E := ∅) hn hF hp hcore hd (Or.inl rfl)
  rw [card_empty] at h₁
  have h₂ := positive_wings hF hc hp hw ho
  dsimp only at h₂
  rw [he] at h₂
  have h₃ := Nat.pow_le_pow_left (Nat.sub_le (n-1-s) (c-1)) 2
  have h₄ := step2_numeric (by omega : 819 ≤ n-1) hs hu (spaced_stock hn hF hs hmin)
  unfold outsideQ at h₁
  omega

theorem step_two_exclusion (hn : 820 ≤ n) (hF : Admissible n F)
    (hc : c ∈ shortCore n F (s-1)) (hd : n-1 < (shortRows F).card)
    (hs : 3*(n-1) ≤ 8*s) (hu : 1000*s ≤ 502*(n-1))
    (hw : W ∈ F) (hom : c ∉ W) (hsize : W.card = s) :
    F.card < n.choose 2+1 := by
  obtain ⟨hc',hm⟩ := mem_shortCore.mp hc
  have hmin (A) (ha : A ∈ F) (he : c ∉ A) : s ≤ A.card := by
    have h := mt (hm A ha) he
    omega
  obtain ⟨v,hv,hp⟩ := span_pivot hF
  rcases le_total c v with h|h
  · obtain ⟨Z,rfl⟩ := Nat.exists_eq_add_of_le h
    exact oriented_step_two hn hF hp hc' hd hs hu hmin hw hom hsize
  let G := F.image (reflectMember n)
  have ground {A} (ha : A ∈ F) : A ⊆ Icc 1 n := fun _ hx => mem_Icc.mpr (hF.1.1.1 A ha _ hx)
  have inj : Set.InjOn (reflectMember n) (↑F : Set (Finset ℕ)) := by
    intro A ha B hb eq
    have he := congrArg (reflectMember n) eq
    rwa [reflected_member_involutive (ground ha),reflected_member_involutive (ground hb)] at he
  have hg : G.card = F.card := card_image_of_injOn inj
  have hshort : (shortRows F).card ≤ (shortRows G).card := by
    apply card_le_card_of_injOn (reflectMember n)
    · intro A ha
      obtain ⟨ha,hl⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_image.mpr ⟨A,ha,rfl⟩,
        (reflect_card_on_ground (ground ha)).trans_le hl⟩
    · exact inj.mono (show (↑(shortRows F) : Set (Finset ℕ)) ⊆ ↑F from
        fun _ h => (mem_filter.mp h).1)
  have hmin' (A) (ha : A ∈ G) (he : reflectPoint n c ∉ A) : s ≤ A.card := by
    obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
    rw [reflect_card_on_ground (ground hb)]
    exact hmin _ hb (fun h' => he (mem_image.mpr ⟨c,h',rfl⟩))
  have hp' : Pivot G (reflectPoint n c + (c-v)) := by
    intro A ha
    obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
    obtain ⟨x,hx,y,hy,hx',hy'⟩ := hp B hb
    have := (mem_Icc.mp hc').2
    refine ⟨_,mem_image.mpr ⟨y,hy,rfl⟩,_,mem_image.mpr ⟨x,hx,rfl⟩,?_⟩
    unfold reflectPoint
    omega
  rw [← hg]
  exact oriented_step_two hn (reflected_admissible hF) hp' (reflect_ground hc') (hd.trans_le hshort)
    hs hu hmin' (mem_image.mpr ⟨W,hw,rfl⟩) (mt (reflect_mem_iff_ground (ground hw) hc').mp hom)
    ((reflect_card_on_ground (ground hw)).trans hsize)

theorem dense_three_eighths {n : ℕ} {F : Finset (Finset ℕ)}
    (hn : 820 ≤ n) (hF : Admissible n F) (hbig : n.choose 2 + 1 < F.card)
    (hd : n-1 < (shortRows F).card) :
    ∃ r s c, 2 ≤ r ∧ r ≤ s ∧ 6 < s ∧ s+(3*n+2)/10 < n ∧
      (shortCore n F r).card ≤ 1 ∧ (∀ j < r, 1 < (shortCore n F j).card) ∧
      shortCore n F s = ∅ ∧ c ∈ shortCore n F (s-1) ∧
      (∃ B ∈ F, c ∉ B ∧ B.card = s) ∧
      PriceTests n r (n-2) F ∧ PriceTests n s (contactBudget n s) F ∧
      17*(n-1) < 200*s ∧ 8*s < 3*(n-1) := by
  obtain ⟨r,s,c,h₂,hrs,hs,hu,hr,hfirst,he,hc,⟨B,hb,hom,hsize⟩,hp,hq,hl,ht⟩ :=
    dense_window hn hF hbig hd
  refine ⟨r,s,c,h₂,hrs,hs,hu,hr,hfirst,he,hc,⟨B,hb,hom,hsize⟩,hp,hq,hl,?_⟩
  by_contra! hh
  exact hbig.asymm (step_two_exclusion hn hF hc hd hh ht hb hom hsize)

#print axioms spaced_stock
#print axioms step_two_exclusion
#print axioms dense_three_eighths
end Erdos272.Nonstarred.Cutoff820.AllOrders
