import Nonstarred.Cutoff820.AllOrders.FamilyPitch
import Nonstarred.Cutoff820.LargeOmitter.Intervals
import Nonstarred.Cutoff820.AllOrders.FirstColumn
import Nonstarred.Cutoff820.AllOrders.RankReduction
import Nonstarred.OneSidedAssemblyLean.ReflectWitnesses

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Primitive
open Finset
open scoped Classical

variable {n s c Z : ℕ} {F : Finset (Finset ℕ)}

def intervals (n c : ℕ) (F : Finset (Finset ℕ)) :=
  (Icc (c+1) n ×ˢ Icc (c+1) n).filter fun p => p.1 ≤ p.2 ∧ Icc p.1 p.2 ∈ F

theorem interval_budget (hp : Pivot F (c+Z)) :
    (intervals n c F).card + (absentEnclosures F (positiveQ n c F)).card ≤
      (positiveQ n c F).card + 1 + (n-c) := by
  let I := intervals n c F
  let E := enclosingPairs (c+1) n I
  let H := E.filter fun p => Icc p.1 p.2 ∉ F
  let f := fun p : ℕ × ℕ => ({p.1,p.2} : Finset ℕ)
  have spec (p) (h : p ∈ I) :
      c+1 ≤ p.1 ∧ p.1 ≤ c+Z ∧ c+Z ≤ p.2 ∧ p.2 ≤ n := by
    obtain ⟨he,_,ha⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp he
    obtain ⟨x,hx',y,hy',h₁,h₂⟩ := hp _ ha
    exact ⟨(mem_Icc.mp hx).1,(mem_Icc.mp hx').1.trans h₁,
      h₂.trans (mem_Icc.mp hy').2,(mem_Icc.mp hy).2⟩
  have ord (p) (h : p ∈ E) : p.1 < p.2 := by
    obtain ⟨_,q,hq,hx,hy⟩ := mem_filter.mp h
    exact hx.trans_le (((mem_filter.mp hq).2.1).trans hy.le)
  have he : E.card ≤ (positiveQ n c F).card := by
    apply card_le_card_of_injOn f
    · intro p h
      have hl := ord p h
      obtain ⟨he,q,hq,hx,hy⟩ := mem_filter.mp h
      obtain ⟨hs,ht⟩ := mem_product.mp he
      obtain ⟨hs,hs'⟩ := mem_Icc.mp hs
      obtain ⟨ht,ht'⟩ := mem_Icc.mp ht
      have hu : f p ⊆ noncentralGround n c := by
        intro x hx'
        simp only [f,mem_insert,mem_singleton] at hx'
        exact mem_erase.mpr ⟨by omega,mem_Icc.mpr (by omega)⟩
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hu,card_pair hl.ne⟩,
        p.1,p.2,q.1,q.2,rfl,⟨(mem_filter.mp hq).2.2,?_⟩,hx,hy⟩,?_⟩
      · intro h'
        have := (mem_Icc.mp h').1
        omega
      · intro x hx'
        simp only [f,mem_insert,mem_singleton] at hx'
        omega
    · intro p h q h' eq
      have h₁ := ord p h
      have h₂ := ord q h'
      have hs : p.1 ∈ f q := by rw [← eq]; simp [f]
      have ht : p.2 ∈ f q := by rw [← eq]; simp [f]
      simp only [f,mem_insert,mem_singleton] at hs ht
      exact Prod.ext (by omega) (by omega)
  have habs : (absentEnclosures F (positiveQ n c F)).card ≤ H.card := by
    refine le_trans (card_le_card ?_) (card_image_le (f := f) (s := H))
    intro e he'
    obtain ⟨hq,hn⟩ := mem_filter.mp he'
    obtain ⟨s,t,l,r,eq,hi,hcs,hsl,hl,hr,hrt⟩ := positive_spec hp _ hq
    have ht : t ∈ e := by rw [eq]; simp
    have sub := (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
    have htn := (mem_Icc.mp (mem_erase.mp (sub ht)).2).2
    have hI : (l,r) ∈ I := mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_Icc.mpr ⟨by omega,by omega⟩,mem_Icc.mpr ⟨by omega,by omega⟩⟩,by omega,hi⟩
    have hE : (s,t) ∈ E := mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_Icc.mpr ⟨by omega,by omega⟩,mem_Icc.mpr ⟨by omega,by omega⟩⟩,(l,r),hI,hsl,hrt⟩
    exact mem_image.mpr ⟨(s,t),mem_filter.mpr ⟨hE,fun h => hn ⟨s,t,by omega,eq,h⟩⟩,eq.symm⟩
  have hdis : Disjoint I H := disjoint_left.mpr fun _ hi hh =>
    (mem_filter.mp hh).2 (mem_filter.mp hi).2.2
  change I.card + _ ≤ _
  by_cases h : I.Nonempty
  · obtain ⟨p,hp'⟩ := h
    obtain ⟨h₁,h₂,h₃,h₄⟩ := spec p hp'
    have h := interval_allowance (h₁.trans h₂) le_rfl (h₃.trans h₄) spec
      (show H ⊆ E from filter_subset _ _) hdis
    change I.card + H.card ≤ E.card + 1 + (n-(c+1)) - (c+Z-(c+Z)) at h
    omega
  · have h' : H = ∅ := not_nonempty_iff_eq_empty.mp (by
      rintro ⟨p,hp'⟩
      obtain ⟨_,q,hq,_⟩ := mem_filter.mp (mem_filter.mp hp').1
      exact h ⟨q,hq⟩)
    rw [h',card_empty] at habs
    rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    omega

#print axioms interval_budget
end Erdos272.Nonstarred.Cutoff820.AllOrders.Primitive

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Primitive.First
open Finset

/-- Cumulative ceilings for the eight nonzero jumps, in millionths. -/
def credit (h : ℕ) :=
  if h < 3 then 0 else if h < 4 then 4666667 else if h < 6 then 33166667
  else if h < 8 then 44833334 else if h < 10 then 64083334 else if h < 12 then 69483334
  else if h < 20 then 92983334 else if h < 32 then 108983334 else 117983334

def charge86 (h : ℕ) := credit h - credit (h-1)

theorem step86 (i : ℕ) :
    price i ≤ price (i+1) ∧ credit i ≤ credit (i+1) ∧
    1000000*(price (i+1)-price i) ≤ (i+1)*(credit (i+1)-credit i) := by
  by_cases hi : i < 32
  · interval_cases i <;> decide +kernel
  · have eq (x : ℕ) (h : 32 ≤ x) : price x = 1296 ∧ credit x = 117983334 := by
      simp only [price,credit,if_neg (by omega : ¬ x < 3),if_neg (by omega : ¬ x < 4),
        if_neg (by omega : ¬ x < 6),if_neg (by omega : ¬ x < 8),if_neg (by omega : ¬ x < 10),
        if_neg (by omega : ¬ x < 12),if_neg (by omega : ¬ x < 20),if_neg (by omega : ¬ x < 32),
        and_self]
    obtain ⟨h₁,h₂⟩ := eq i (by omega)
    obtain ⟨h₃,h₄⟩ := eq (i+1) (by omega)
    simp [h₁,h₂,h₃,h₄]

theorem total86 (m : ℕ) : ∑ h ∈ Icc 1 m, charge86 h = credit m := by
  induction m with
  | zero => simp [credit]
  | succ m ih =>
    rw [show Icc 1 (m+1) = insert (m+1) (Icc 1 m) by
          ext i; simp only [mem_Icc,mem_insert]; omega,
      sum_insert (by simp),ih,charge86,Nat.add_sub_cancel,Nat.sub_add_cancel (step86 m).2.1]

theorem long86 (a b w : ℕ) (hh : 450 ≤ a+b) (hw : w ≤ b) :
    100*(slots a b w).card ≤ 86*fullPairs a b w := by
  let r := w-1
  have hr : r ≤ b := by unfold r; omega
  have hd := (primitive_sieve a b r hr).trans (Nat.cast_le.mpr (reserve_le a b w hw))
  have hw₁ : (r : ℚ) ≤ w := by exact_mod_cast (show r ≤ w by unfold r; omega)
  have hw₂ : (b : ℚ)-r ≤ (b : ℚ)+1-w := by
    have h : (w : ℚ) ≤ (r : ℚ)+1 := by exact_mod_cast (show w ≤ r+1 by unfold r; omega)
    linarith
  have h₁ : 0 ≤ (b : ℚ)+1-w := by
    have h : (w : ℚ) ≤ b := by exact_mod_cast hw
    linarith
  have hs : ((slots a b w).card : ℚ) ≤ ((a : ℚ)+1)*(b+1-(w : ℚ)) := by
    have h : ((slots a b w).card : ℚ) ≤ ↑((a+1)*(b+1-w) : ℕ) := by exact_mod_cast slots_le a b w
    push_cast [Nat.cast_sub (show w ≤ b+1 by omega)] at h
    exact h
  have h₂ : 450 ≤ (a : ℚ)+b := by exact_mod_cast hh
  have he : 100*((slots a b w).card : ℚ) ≤ 86*fullPairs a b w := by
    nlinarith only [hs,hd,h₂,mul_le_mul_of_nonneg_left hw₂ (Nat.cast_nonneg (α := ℚ) r),
      mul_le_mul_of_nonneg_right hw₁ h₁, mul_nonneg (Nat.cast_nonneg (α := ℚ) w) h₁,
      sq_nonneg (((a : ℚ)+1+w)-(b+1-(w : ℚ))),sq_nonneg ((a : ℚ)+b-450)]
  exact_mod_cast he

theorem prefix86 : Prefix 0 86 price := by
  intro a b w hs _ hw _
  by_cases hh : a+b ≤ 449
  · exact prefix_small a b w hs hh hw
  · exact (long86 a b w (by omega) hw).trans (Nat.le_add_right _ _)

theorem slots86 {n c Z : ℕ} {F : Finset (Finset ℕ)}
    (hn : 1 ≤ n) (hF : Admissible n F) (hv : Pivot F (c+Z)) :
    100*(rootedAPs F c).card ≤
      86*(∑ d ∈ apSteps n, (usable (cutIndex Z d) (apSlots n c F d)).card) + 120*(n-1) := by
  have hm : Monotone price := monotone_nat_of_le_succ (fun i => (step86 i).1)
  have hq : ∑ h ∈ Icc 1 1599, charge86 h ≤ 120000000 := by rw [total86]; decide
  have h := slot_excess (z := 0) (l := 86) (scale := 1000000) hn hF hv le_rfl (by simp) (by decide)
    tail_columns.1 prefix86 hm (by decide) (fun i hi => by
      have hpos := (mem_Icc.mp hi).1
      obtain _|i := i
      · omega
      · simpa only [charge86,Nat.add_sub_cancel] using (step86 i).2.2) hq
  omega

theorem family86 {n c Z : ℕ} {F : Finset (Finset ℕ)}
    (hn : 1 ≤ n) (hF : Admissible n F) (hv : Pivot F (c+Z)) :
    100*(rootedAPs F c).card ≤
      86*(coveredPairs n c F \ positiveQ n c F).card + 120*(n-1) := by
  exact (slots86 hn hF hv).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left 86 (safe_packing hF (positive_spec hv))) _)

#print axioms slots86
#print axioms family86
end Erdos272.Nonstarred.Cutoff820.AllOrders.Primitive.First

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset Primitive
open scoped Classical

variable {n c s Z : ℕ} {F : Finset (Finset ℕ)} {A W : Finset ℕ}

theorem span_pivot (hF : Admissible n F) : ∃ v ∈ Icc 1 n, Pivot F v := by
  let S := (Icc 1 n).filter (fun x => ∃ B ∈ F, x ∈ B ∧ ∀ y ∈ B, x ≤ y)
  have lower (B) (hb : B ∈ F) : ∃ x ∈ B, x ∈ S := by
    have h := nonempty_iff_ne_empty.mpr (hF.1.2 _ hb)
    have hx := min'_mem B h
    exact ⟨_,hx,mem_filter.mpr ⟨mem_Icc.mpr (hF.1.1.1 _ hb _ hx),B,hb,hx,
      fun _ hy => min'_le _ _ hy⟩⟩
  obtain ⟨B,hb,_⟩ := hF.2 0
  obtain ⟨x,_,hx⟩ := lower B hb
  have h : S.Nonempty := ⟨x,hx⟩
  obtain ⟨hv,D,hd,_,hmin⟩ := mem_filter.mp (max'_mem S h)
  refine ⟨_,hv,?_⟩
  intro A ha
  obtain ⟨y,hy,hy'⟩ := lower A ha
  obtain ⟨z,hz⟩ := admissible_members_meet hF ha hd
  exact ⟨y,hy,z,(mem_inter.mp hz).1,le_max' _ _ hy',hmin z (mem_inter.mp hz).2⟩

theorem long_interval (hn : 820 ≤ n) (hF : Admissible n F) (hp : Pivot F (c+Z))
    (ha : A ∈ F) (hc : c ∉ A) (hsize : 502*(n-1) < 1000*A.card)
    (hap : NonemptyAP A) : ∃ p ∈ intervals n c F, Icc p.1 p.2 = A := by
  obtain ⟨x,d,k,hd,hk,h⟩ := hap
  have he : A = (range k).image (fun i => x+i*d) := by
    ext t
    simp only [h,mem_image,mem_range]
    exact exists_congr fun _ => and_congr_right fun _ => eq_comm
  have hle : A.card ≤ k := by rw [he]; exact card_image_le.trans_eq (card_range k)
  have hx := hF.1.1.1 _ ha _ ((h _).mpr ⟨0,hk,rfl⟩)
  have hy := hF.1.1.1 _ ha _ ((h _).mpr ⟨k-1,by omega,rfl⟩)
  have hd' : d = 1 := by
    by_contra! hne
    have := Nat.mul_le_mul_left (k-1) (by omega : 2 ≤ d)
    omega
  subst d
  have hi : Icc x (x+(k-1)) = A := by
    ext t
    rw [mem_Icc,h]
    constructor
    · intro ht
      exact ⟨t-x,by omega,by omega⟩
    · rintro ⟨j,hj,rfl⟩
      omega
  obtain ⟨_,_,z,hz,_,hz'⟩ := hp _ ha
  rw [← hi] at hz hc
  have := mem_Icc.mp hz
  rw [mem_Icc] at hc
  refine ⟨(x,x+(k-1)),mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_Icc.mpr ⟨by omega,by omega⟩,mem_Icc.mpr ⟨by omega,by omega⟩⟩,
    Nat.le_add_right _ _,?_⟩,hi⟩
  exact hi.symm ▸ ha

theorem high_decomposition (hn : 820 ≤ n) (hF : Admissible n F) (hp : Pivot F (c+Z))
    (hmin : ∀ A ∈ F, c ∉ A → 502*(n-1) < 1000*A.card) :
    F.card ≤ (shortRows F).card + (rootedLargeCrooked F c).card +
      (rootedAPs F c).card + (intervals n c F).card + (crookedOff F c).card := by
  let I := (intervals n c F).image (fun p => Icc p.1 p.2)
  have sub : F ⊆ shortRows F ∪ rootedLargeCrooked F c ∪ rootedAPs F c ∪ I ∪ crookedOff F c := by
    intro A ha
    simp only [mem_union]
    by_cases h : A.card ≤ 3
    · exact Or.inl (Or.inl (Or.inl (Or.inl (mem_filter.mpr ⟨ha,h⟩))))
    by_cases hc : c ∈ A
    · by_cases hap : NonemptyAP A
      · exact Or.inl (Or.inl (Or.inr (mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_filter.mpr ⟨ha,hc⟩,by omega⟩,hap⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (mem_filter.mpr
          ⟨mem_filter.mpr ⟨ha,hap⟩,hc,by omega⟩))))
    · by_cases hap : NonemptyAP A
      · exact Or.inl (Or.inr (mem_image.mpr (long_interval hn hF hp ha hc (hmin _ ha hc) hap)))
      · exact Or.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨ha,hap⟩,hc⟩)
  have hi : I.card ≤ (intervals n c F).card := card_image_le
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) le_rfl)) hi)) le_rfl))

theorem oriented_high (hn : 820 ≤ n) (hF : Admissible n F) (hp : Pivot F (c+Z))
    (hc : c ∈ Icc 1 n) (hd : n-1 < (shortRows F).card)
    (hmin : ∀ A ∈ F, c ∉ A → 502*(n-1) < 1000*A.card)
    (hw : W ∈ F) (hom : c ∉ W) (hu : W.card+(3*n+2)/10 < n) :
    F.card < n.choose 2 + 1 := by
  let V := noncentralGround n c
  let R := rootedLargeCrooked F c
  let Q := positiveQ n c F
  let M := missing V (edges F V c)
  have hV : V.card = n-1 := by
    unfold V noncentralGround
    rw [card_erase_of_mem hc,Nat.card_Icc,Nat.add_sub_cancel]
  have hS : c ∈ shortCore n F 3 := mem_shortCore.mpr ⟨hc,fun A ha h => by
    by_contra he
    have := hmin A ha he
    omega⟩
  have hshort := short_rows_bound hF hS
  apply geometric_last_branch hn hF hc hw hom (by omega) (hd.trans_le hshort)
  dsimp only
  have he : M.card + (edges F V c).card = (n-1).choose 2 := by
    unfold M missing
    rw [card_sdiff_add_card_eq_card (show edges F V c ⊆ V.powersetCard 2 from filter_subset _ _),
      card_powersetCard,hV]
  have hq : Q ⊆ enclosures F V c := filter_subset _ _
  have hm := card_sdiff_add_card_eq_card (show Q ⊆ M from hq.trans (enclosure_missing hF))
  have h₁ := high_decomposition hn hF hp hmin
  have h₂ := interval_budget (n := n) hp
  have h₃ := First.family86 (by omega : 1 ≤ n) hF hp
  have h₄ := discount_budget (t := 14) (by decide) hF hc
    (show R ⊆ crookedMembers F from filter_subset _ _)
    (fun _ h => (mem_filter.mp h).2.2) (fun _ h => (mem_filter.mp h).2.1) hq
  have h₅ := card_le_card hq
  have h₆ : n.choose 2 = (n-1).choose 2 + (n-1) := by
    have h := Nat.choose_succ_succ' (n-1) 1
    rw [Nat.choose_one_right,show n-1+1 = n by omega] at h
    exact h.trans (Nat.add_comm _ _)
  have := (mem_Icc.mp hc).1
  unfold M at he hm
  unfold R at h₄
  unfold Q at hm h₄ h₅
  unfold V at hV he hm h₅
  omega

/-- Reflect the entire family when its common span pivot is left of the center. -/
theorem high_omitter (hn : 820 ≤ n) (hF : Admissible n F)
    (hc : c ∈ shortCore n F (s-1)) (hd : n-1 < (shortRows F).card)
    (hlarge : 502*(n-1) < 1000*s) (hu : s+(3*n+2)/10 < n)
    (hw : W ∈ F) (hom : c ∉ W) (hsize : W.card = s) :
    F.card < n.choose 2+1 := by
  obtain ⟨hc',hm⟩ := mem_shortCore.mp hc
  have hmin (A) (ha : A ∈ F) (he : c ∉ A) : 502*(n-1) < 1000*A.card := by
    have h := mt (hm A ha) he
    omega
  obtain ⟨v,hv,hp⟩ := span_pivot hF
  rcases le_total c v with h|h
  · obtain ⟨Z,rfl⟩ := Nat.exists_eq_add_of_le h
    exact oriented_high hn hF hp hc' hd hmin hw hom (by omega)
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
  have hmin' (A) (ha : A ∈ G) (he : reflectPoint n c ∉ A) : 502*(n-1) < 1000*A.card := by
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
  exact oriented_high hn (reflected_admissible hF) hp' (reflect_ground hc') (hd.trans_le hshort)
    hmin' (mem_image.mpr ⟨W,hw,rfl⟩) (mt (reflect_mem_iff_ground (ground hw) hc').mp hom)
    (by rw [reflect_card_on_ground (ground hw),hsize]; exact hu)

/-- This split uses the original threshold witnesses, including the case r = s. -/
theorem remaining_dense (hn : 820 ≤ n) (hF : Admissible n F)
    (hbig : n.choose 2+1 < F.card) (hc : c ∈ shortCore n F (s-1))
    (hd : n-1 < (shortRows F).card) (hu : s+(3*n+2)/10 < n)
    (hw : W ∈ F) (hom : c ∉ W) (hsize : W.card = s) :
    1000*s ≤ 502*(n-1) := by
  exact le_of_not_gt fun h => (not_lt_of_ge hbig.le)
    (high_omitter hn hF hc hd h hu hw hom hsize)

#print axioms remaining_dense
#print axioms oriented_high
#print axioms high_omitter
end Erdos272.Nonstarred.Cutoff820.AllOrders
