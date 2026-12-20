import Nonstarred.Cutoff820.AllOrders.FewHigh
import Nonstarred.Cutoff820.AllOrders.ExceptionalCount

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset Primitive
open scoped Classical
variable {n s c Z : ℕ} {F : Finset (Finset ℕ)}

theorem few_high (hn : 820 ≤ n) (hF : Admissible n F)
    (hc : c ∈ shortCore n F (s-1)) (hs : 3*n ≤ 10*s)
    (hfew : (shortRows F).card ≤ n-1) : F.card ≤ n.choose 2 := by
  have hsq := Nat.pow_le_pow_left hs 2
  have hl : 729*n ≤ 400*s^2 := by nlinarith only [hsq,Nat.mul_le_mul_right n hn,hn]
  obtain ⟨hc',hm⟩ := mem_shortCore.mp hc
  have hmin (A) (ha : A ∈ F) (he : c ∉ A) : s ≤ A.card := by
    have h := mt (hm A ha) he
    omega
  obtain ⟨v,hv,hp⟩ := span_pivot hF
  rcases le_total c v with h|h
  · obtain ⟨Z,rfl⟩ := Nat.exists_eq_add_of_le h
    exact few_high_oriented hn hF hp (mem_Icc.mp hv).2 hc' hs hmin hfew
      (omitter_charge hn hF hc hl)
  let G := F.image (reflectMember n)
  have ground {A} (ha : A ∈ F) : A ⊆ Icc 1 n := fun _ hx => mem_Icc.mpr (hF.1.1.1 A ha _ hx)
  have inj : Set.InjOn (reflectMember n) (↑F : Set (Finset ℕ)) := by
    intro A ha B hb eq
    have he := congrArg (reflectMember n) eq
    rwa [reflected_member_involutive (ground ha),reflected_member_involutive (ground hb)] at he
  have hg : G.card = F.card := card_image_of_injOn inj
  have hshort : (shortRows G).card ≤ n-1 := by
    have hsub : shortRows G ⊆ (shortRows F).image (reflectMember n) := by
      intro A ha
      obtain ⟨ha,h₁⟩ := mem_filter.mp ha
      obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
      rw [reflect_card_on_ground (ground hb)] at h₁
      exact mem_image.mpr ⟨B,mem_filter.mpr ⟨hb,h₁⟩,rfl⟩
    exact (card_le_card hsub).trans (card_image_le.trans hfew)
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
  have hcg : reflectPoint n c ∈ shortCore n G (s-1) := by
    refine mem_shortCore.mpr ⟨reflect_ground hc',?_⟩
    intro A ha ht
    by_contra hh
    have := hmin' A ha hh
    omega
  rw [← hg]
  exact few_high_oriented hn (reflected_admissible hF) hp' hz (reflect_ground hc') hs hmin'
    hshort (omitter_charge hn (reflected_admissible hF) hcg hl)

/-- Integer form of the large-price interpolation. X excludes all the
short rows restored in the first term. P and G may overcount them. -/
theorem joint_budget (hn : 820 ≤ n) (hF : Admissible n F)
    (hc : c ∈ shortCore n F (s-1)) (hfew : (shortRows F).card ≤ n-1)
    (ht : 5*n ≤ 2*s^2) :
    let T := 2*s^2
    let P := (ordinaryRows F).card
    let X := (rootedLargeCrooked F c).card
    let G := (nonunitRows F).card
    4*T*F.card ≤ 4*T*(G+n) + 4*(T-5*n)*(P+X) + 20*n*X +
      5*n^3 + 20*n^2 + T*n := by
  intro T P X G
  let Y := (crookedOff F c).card
  let I := ∑ A ∈ crookedOff F c, (intrinsic A).card
  have hsub : F ⊆ ordinaryRows F ∪ crookedOff F c ∪ nonunitRows F ∪
      rootedLargeCrooked F c ∪ shortRows F := by
    intro A ha
    by_cases hs : A.card ≤ 3
    · exact mem_union_right _ (mem_filter.mpr ⟨ha,hs⟩)
    by_cases hp : NonemptyAP A
    · by_cases hi : A ∈ ordinaryRows F
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ hi)))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _
          (mem_filter.mpr ⟨ha,by omega,hp,hi⟩)))
    have hk : A ∈ crookedMembers F := mem_filter.mpr ⟨ha,hp⟩
    by_cases hx : c ∈ A
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hk,hx,by omega⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_union_right _ (mem_filter.mpr ⟨hk,hx⟩))))
  have hcard : F.card ≤ P+Y+G+X+n :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add_right
        ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
      (hfew.trans (Nat.sub_le _ _))))
  have hs : crookedOff F c ⊆ F := (filter_subset _ _).trans (filter_subset _ _)
  have hprice : 4*I+4*n*P ≤ n^3+4*n^2 := by
    have hp := occupied_estimate hF hs n
    unfold I P
    nlinarith only [hp,choose3_eq n,hn,Nat.mul_le_mul_right n hn]
  have hy : 4*T*Y ≤ 20*I+T*n := omitter_charge hn hF hc (by omega)
  have he : T-5*n+5*n = T := Nat.sub_add_cancel ht
  linarith only [Nat.mul_le_mul_left (4*T) hcard,hy,hprice,
    congrArg (fun t => t*(P+X)) he]

#print axioms joint_budget

theorem residual (hn : 820 ≤ n) (hF : Admissible n F) (hbig : n.choose 2+1 < F.card) :
    ∃ r s c B, 2 ≤ r ∧ r ≤ s ∧ 6 < s ∧
      (shortCore n F r).card ≤ 1 ∧ (∀ j < r, 1 < (shortCore n F j).card) ∧
      shortCore n F s = ∅ ∧ c ∈ shortCore n F (s-1) ∧
      B ∈ F ∧ c ∉ B ∧ B.card = s ∧
      (shortRows F).card ≤ n-1 ∧
      PriceTests n r (n-2) F ∧ PriceTests n s (contactBudget n s) F ∧
      ((400*s^2 < 729*n ∧ 6 < r ∧ (∀ A ∈ F, 3 ≤ A.card) ∧ (shortRows F).card ≤ 1) ∨
       (729*n ≤ 400*s^2 ∧ 5*n < 2*s^2 ∧ 77*n < 1000*s ∧ 10*s < 3*n ∧
        OmitterCharge n s c F)) := by
  obtain ⟨r,s,c,B,h₂,hrs,hs,_,hr,hfirst,he,hc,hb,ho,hsize,_,_,_,_,hfew,hp,hq,h⟩ :=
    remaining_cases hn hF hbig
  have hb' : B ∈ F := (mem_sdiff.mp hb).1
  refine ⟨r,s,c,B,h₂,hrs,hs,hr,hfirst,he,hc,hb',ho,hsize,hfew,hp,hq,?_⟩
  rcases h with h|⟨hl,_,hy⟩|ht
  · exact Or.inl h
  · exact (hy (omitter_charge hn hF hc hl)).elim
  have hl : 729*n ≤ 400*s^2 := by omega
  have hy := omitter_charge hn hF hc hl
  refine Or.inr ⟨hl,ht,?_,?_,hy⟩
  · by_contra! hh
    have := few_range hn hF hfew (mem_shortCore.mp hc).1 hb' ho hsize ht.le hh hy
    omega
  · by_contra! hh
    have := few_high hn hF hc hh hfew
    omega

#print axioms few_high
#print axioms residual
end Erdos272.Nonstarred.Cutoff820.AllOrders
