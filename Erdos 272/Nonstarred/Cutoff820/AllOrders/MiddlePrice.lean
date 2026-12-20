import Nonstarred.Cutoff820.AllOrders.OmitterStock
import Nonstarred.Cutoff820.AllOrders.Pitch83
import Nonstarred.Cutoff820.AllOrders.DenseGeometry
namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset Primitive
open scoped Classical

variable {n c Z t K : ℕ} {F : Finset (Finset ℕ)} {W : Finset ℕ} {E : Finset (Finset ℕ)}

/-- Discounts and allowances are both measured in hundredths. -/
def pitchAvailable (N Z t K : ℕ) : Prop :=
  (t = 14 ∧ K = 120) ∨
  (t = 17 ∧ K = 100 ∧ 2*N ≤ 100*Z) ∨
  (t = 22 ∧ K = 140 ∧ 8*N ≤ 100*Z) ∨
  (t = 25 ∧ K = 140 ∧ 11*N ≤ 100*Z) ∨
  (t = 28 ∧ K = 150 ∧ 14*N ≤ 100*Z) ∨
  (t = 33 ∧ K = 160 ∧ 19*N ≤ 100*Z) ∨
  (t = 35 ∧ K = 150 ∧ 21*N ≤ 100*Z) ∨
  (t = 42 ∧ K = 150 ∧ 27*N ≤ 100*Z) ∨
  (t = 50 ∧ K = 140 ∧ 34*N ≤ 100*Z)

theorem price_menu (hn : 820 ≤ n) (hF : Admissible n F)
    (hp : Pivot F (c+Z)) (hc : c ∈ shortCore n F 3)
    (hd : n-1 < (shortRows F).card) (he : ParityStock n c F E)
    (ha : pitchAvailable (n-1) Z t K) :
    100*F.card + 100*(c-1) + t*(outsideQ n c F).card + (100-2*t)*E.card ≤
      100*(n.choose 2+1) + 100*(spacedOff F c).card + 100*(3*n-5) +
      K*(n-1) + t*(3*(n-1)/4) := by
  have hn' : 1 ≤ n := by omega
  apply dense_second hn hF hp hc hd he
  · unfold pitchAvailable at ha
    omega
  rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩|
    ⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩
  · exact First.slots86 hn' hF hp
  · exact slots83 hn' hF hp h
  · exact slots78 hn' hF hp h
  · exact slots75 hn' hF hp h
  · exact slots72 hn' hF hp h
  · exact slots67 hn' hF hp h
  · exact slots65 hn' hF hp h
  · exact slots58 hn' hF hp h
  · exact slots50 hn' hF hp h

/-- Both corrections in the second comparison, for every applicable price.
The number of spaced omitters is still its actual value. -/
theorem geometric_menu (hn : 820 ≤ n) (hF : Admissible n F)
    (hp : Pivot F (c+Z)) (hz : c+Z ≤ n) (hc : c ∈ shortCore n F 3)
    (hd : n-1 < (shortRows F).card) (hw : W ∈ F) (ho : c ∉ W)
    (hs : ∀ A ∈ F, c ∉ A → W.card ≤ A.card) (odd : Bool)
    (hodd : odd = true → ∃ T ∈ F, ∀ x ∈ T, ¬ 2 ∣ gapSize c x)
    (ha : pitchAvailable (n-1) Z t K) :
    1600*F.card + 1600*(c-1) + 8*t*(n-1-W.card)^2 +
      (if odd then (100-2*t)*(2*(n-1)^2) else 0) ≤
      1600*(n.choose 2+1) + 1600*(spacedOff F c).card + 1600*(3*n-5) +
      16*K*(n-1) + 16*t*(3*(n-1)/4) + 4*t*(2*(n-1)+loss4 n c Z W.card) +
      (if odd then (100-2*t)*((n-c)^2+16*(n-1)) else 0) := by
  have hb := (mem_shortCore.mp hc).1
  have h₁ := Nat.mul_le_mul_left t (outside_lower hF hb hp hz hw ho hs)
  cases odd with
  | false =>
    have h := price_menu (E := ∅) hn hF hp hc hd (Or.inl rfl) ha
    rw [card_empty,mul_zero] at h
    simp only [Bool.false_eq_true,if_false]
    linarith only [h,h₁]
  | true =>
    obtain ⟨T,ht,ho'⟩ := hodd rfl
    have h := price_menu (E := (outsideQ n c F).filter (EvenPair c)) hn hF hp hc hd
      (Or.inr ⟨⟨T,ht,ho'⟩,rfl⟩) ha
    have h₂ := Nat.mul_le_mul_left (100-2*t) (even_stock hn hb hF ht ho')
    unfold outsideQ at h h₁
    simp only [if_true]
    linarith only [h,h₁,h₂]

private theorem sq_incr {A S Z : ℕ} (h : A ≤ S) :
    A^2 + (S-Z)^2 ≤ S^2 + (A-Z)^2 := by
  have h₁ := Nat.pow_le_pow_left h 2
  by_cases hz : Z ≤ A
  · have ha := Nat.sub_add_cancel hz
    have hs := Nat.sub_add_cancel (hz.trans h)
    nth_rw 1 [← ha]
    rw [← hs]
    rw [Nat.add_sub_cancel]
    nlinarith only [Nat.mul_le_mul_left Z (Nat.sub_le_sub_right h Z)]
  · by_cases he : Z ≤ S
    · have ha : A ≤ Z := by omega
      have hs := Nat.sub_add_cancel he
      have h₂ := Nat.pow_le_pow_left ha 2
      nlinarith only [h₂,congrArg (fun x => x^2) hs,Nat.zero_le ((S-Z)*Z),
        Nat.zero_le ((A-Z)^2)]
    · rw [Nat.sub_eq_zero_of_le (by omega : S ≤ Z)]
      omega

theorem pivot_missing (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hp : Pivot F (c+Z)) (hz : c+Z ≤ n) (hw : W ∈ F) (ho : c ∉ W)
    (hs : ∀ A ∈ F, c ∉ A → W.card ≤ A.card) :
    (n-1-W.card-Z)^2 ≤ 2*(outsideQ n c F).card + (n-1) := by
  have h := omitted_square hF hc hw ho
  dsimp only at h
  have h₁ := enclosure_area hp hz hs
  have h₂ := sq_incr (Z := Z) (show n-c-W.card ≤ n-1-W.card by
    have := mem_Icc.mp hc
    omega)
  rw [show n-c-W.card-Z = n-c-Z-W.card by omega] at h₂
  have hq : positiveQ n c F ⊆ enclosures F (noncentralGround n c) c := filter_subset _ _
  have h₃ := card_sdiff_add_card_eq_card (hq.trans (enclosure_missing hF))
  unfold outsideQ
  omega

#print axioms geometric_menu
#print axioms pivot_missing

variable {s : ℕ}
set_option maxHeartbeats 800000

private theorem stock_numeric {N s P : ℕ} (hn : 819 ≤ N) (hl : 7*N ≤ 25*s)
    (hu : 8*s ≤ 3*N) (hp : 2*P ≤ (N/2+3-s)^2+(N/3+3-s)^2) :
    500*P+2425*N < 32*(N-s)^2 := by
  have h₁ : 2*(N/2+3-s) ≤ N+6-2*s := by omega
  have h₂ : 3*(N/3+3-s) ≤ N+9-3*s := by omega
  have h : 72*P ≤ 9*(N+6-2*s)^2+4*(N+9-3*s)^2 := by
    nlinarith only [hp,Nat.pow_le_pow_left h₁ 2,Nat.pow_le_pow_left h₂ 2]
  have lift (a b : ℕ) : (↑((a-b)^2 : ℕ) : ℤ) ≤ ((a:ℤ)-b)^2 := by
    rcases le_total b a with h|h
    · rw [Nat.cast_pow,Nat.cast_sub h]
    · rw [Nat.sub_eq_zero_of_le h]
      simpa using sq_nonneg ((a:ℤ)-b)
  have u := lift (N+6) (2*s)
  have v := lift (N+9) (3*s)
  have e : (72:ℤ)*P ≤ 9*↑((N+6-2*s)^2 : ℕ)+4*↑((N+9-3*s)^2 : ℕ) := by
    exact_mod_cast h
  have he : (72:ℤ)*P ≤ 9*((N:ℤ)+6-2*s)^2+4*((N:ℤ)+9-3*s)^2 := by
    have he' := e.trans (add_le_add (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℤ) ≤ 9))
      (mul_le_mul_of_nonneg_left v (by norm_num : (0:ℤ) ≤ 4)))
    push_cast at he'
    exact he'
  have hc : (500:ℤ)*P+2425*N < 32*((N:ℤ)-s)^2 := by
    have h₃ := mul_nonneg (show (0:ℤ) ≤ 25*(s:ℤ)-7*N by omega)
      (show (0:ℤ) ≤ 398928*(N:ℤ)-842400*s+5400000 by omega)
    have h₄ := mul_nonneg (show (0:ℤ) ≤ (N:ℤ)-819 by omega) (show (0:ℤ) ≤ N by omega)
    have h₅ : (819:ℤ) ≤ N := by omega
    nlinarith only [he,h₃,h₄,h₅]
  rw [← Int.ofNat_sub (by omega : s ≤ N)] at hc
  exact_mod_cast hc

/-- Select a discount by pivot position. All four choices leave a uniform
6.4 percent of the squared complement, up to the linear rounding cost. -/
private theorem choose_price {N S M Z : ℕ} (hs : 5*N ≤ 8*S)
    (h₁ : (S-Z)^2 ≤ 2*M + N) (h₂ : S^2 ≤ 4*M + 2*N) :
    ∃ t K, pitchAvailable N Z t K ∧ t ≤ 28 ∧ K ≤ 150 ∧ 32*S^2 ≤ 5*t*M + 70*N := by
  by_cases h : 100*Z < 2*N
  · refine ⟨14,120,Or.inl ⟨rfl,rfl⟩,by decide,by decide,?_⟩
    have he := Nat.pow_le_pow_left (by omega : 121*S ≤ 125*(S-Z)) 2
    nlinarith only [he,h₁,Nat.zero_le N,Nat.zero_le M]
  by_cases g : 100*Z < 8*N
  · refine ⟨17,100,Or.inr (Or.inl ⟨rfl,rfl,by omega⟩),by decide,by decide,?_⟩
    have he := Nat.pow_le_pow_left (by omega : 109*S ≤ 125*(S-Z)) 2
    nlinarith only [he,h₁,Nat.zero_le N,Nat.zero_le M]
  by_cases j : 100*Z < 14*N
  · refine ⟨22,140,Or.inr (Or.inr (Or.inl ⟨rfl,rfl,by omega⟩)),by decide,by decide,?_⟩
    have he := Nat.pow_le_pow_left (by omega : 97*S ≤ 125*(S-Z)) 2
    nlinarith only [he,h₁,Nat.zero_le N,Nat.zero_le M]
  refine ⟨28,150,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,by omega⟩)))),
    by decide,by decide,?_⟩
  omega

theorem oriented_ratio (hn : 820 ≤ n) (hF : Admissible n F)
    (hp : Pivot F (c+Z)) (hz : c+Z ≤ n) (hc : c ∈ Icc 1 n)
    (hd : n-1 < (shortRows F).card)
    (hs : 7*(n-1) ≤ 25*s) (hu : 8*s ≤ 3*(n-1))
    (hmin : ∀ A ∈ F, c ∉ A → s ≤ A.card)
    (hw : W ∈ F) (ho : c ∉ W) (he : W.card = s) :
    F.card < n.choose 2+1 := by
  have hcore : c ∈ shortCore n F 3 := mem_shortCore.mpr ⟨hc,fun A ha h => by
    by_contra h'
    have := hmin A ha h'
    omega⟩
  have h₁ := pivot_missing hF hc hp hz hw ho (by rwa [he])
  rw [he] at h₁
  have h₂ := positive_wings hF hc hp hw ho
  dsimp only at h₂
  rw [he] at h₂
  have h₃ := Nat.pow_le_pow_left (Nat.sub_le (n-1-s) (c-1)) 2
  obtain ⟨t,K,ha,ht,hK,hpay⟩ := choose_price (by omega : 5*(n-1) ≤ 8*(n-1-s)) h₁ (by
    unfold outsideQ; omega)
  have h₄ := stock_numeric (by omega : 819 ≤ n-1) hs hu (two_three_stock hn hF hs hmin)
  have h₅ := price_menu (E := ∅) hn hF hp hcore hd (Or.inl rfl) ha
  rw [card_empty,mul_zero] at h₅
  have h₆ := Nat.mul_le_mul_right (n-1) hK
  have h₇ := Nat.mul_le_mul_right (3*(n-1)/4) ht
  rw [Nat.mul_assoc 5 t] at hpay
  omega

theorem ratio_exclusion (hn : 820 ≤ n) (hF : Admissible n F)
    (hc : c ∈ shortCore n F (s-1)) (hd : n-1 < (shortRows F).card)
    (hs : 7*(n-1) ≤ 25*s) (hu : 8*s ≤ 3*(n-1))
    (hw : W ∈ F) (hom : c ∉ W) (hsize : W.card = s) :
    F.card < n.choose 2+1 := by
  obtain ⟨hc',hm⟩ := mem_shortCore.mp hc
  have hmin (A) (ha : A ∈ F) (he : c ∉ A) : s ≤ A.card := by
    have h := mt (hm A ha) he
    omega
  obtain ⟨v,hv,hp⟩ := span_pivot hF
  rcases le_total c v with h|h
  · obtain ⟨Z,rfl⟩ := Nat.exists_eq_add_of_le h
    exact oriented_ratio hn hF hp (mem_Icc.mp hv).2 hc' hd hs hu hmin hw hom hsize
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
  have hz : reflectPoint n c + (c-v) ≤ n := by
    have := mem_Icc.mp hv
    have := mem_Icc.mp hc'
    unfold reflectPoint
    omega
  rw [← hg]
  exact oriented_ratio hn (reflected_admissible hF) hp' hz (reflect_ground hc') (hd.trans_le hshort)
    hs hu hmin' (mem_image.mpr ⟨W,hw,rfl⟩) (mt (reflect_mem_iff_ground (ground hw) hc').mp hom)
    ((reflect_card_on_ground (ground hw)).trans hsize)

theorem dense_seven_twenty_fifths {n : ℕ} {F : Finset (Finset ℕ)}
    (hn : 820 ≤ n) (hF : Admissible n F) (hbig : n.choose 2 + 1 < F.card)
    (hd : n-1 < (shortRows F).card) :
    ∃ r s c, 2 ≤ r ∧ r ≤ s ∧ 6 < s ∧ s+(3*n+2)/10 < n ∧
      (shortCore n F r).card ≤ 1 ∧ (∀ j < r, 1 < (shortCore n F j).card) ∧
      shortCore n F s = ∅ ∧ c ∈ shortCore n F (s-1) ∧
      (∃ B ∈ F, c ∉ B ∧ B.card = s) ∧
      PriceTests n r (n-2) F ∧ PriceTests n s (contactBudget n s) F ∧
      17*(n-1) < 200*s ∧ 25*s < 7*(n-1) := by
  obtain ⟨r,s,c,h₂,hrs,hs,hu,hr,hfirst,he,hc,⟨B,hb,hom,hsize⟩,hp,hq,hl,ht⟩ :=
    dense_three_eighths hn hF hbig hd
  refine ⟨r,s,c,h₂,hrs,hs,hu,hr,hfirst,he,hc,⟨B,hb,hom,hsize⟩,hp,hq,hl,?_⟩
  by_contra! hh
  exact hbig.asymm (ratio_exclusion hn hF hc hd hh ht.le hb hom hsize)

#print axioms oriented_ratio
#print axioms ratio_exclusion
#print axioms dense_seven_twenty_fifths
end Erdos272.Nonstarred.Cutoff820.AllOrders
