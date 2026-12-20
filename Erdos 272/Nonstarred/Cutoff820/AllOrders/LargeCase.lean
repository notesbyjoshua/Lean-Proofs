import Nonstarred.Cutoff820.AllOrders.FewNat
import Nonstarred.Cutoff820.AllOrders.NonunitArm
import Nonstarred.Cutoff820.AllOrders.Residual
import Nonstarred.Cutoff820.AllOrders.JointIntervals

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset Primitive
open scoped Classical
variable {n s c Z : ℕ} {F : Finset (Finset ℕ)} {W : Finset ℕ}

theorem few_oriented (hn : 820 ≤ n) (hF : Admissible n F)
    (hc : c ∈ shortCore n F (s-1)) (hfew : (shortRows F).card ≤ n-1)
    (hw : W ∈ F) (ho : c ∉ W) (hsize : W.card = s)
    (ht : 5*n < 2*s^2) (hl : 77*n < 1000*s) (hu : 10*s < 3*n)
    (hp : Pivot F (c+Z)) (hz : c+Z ≤ n) : F.card ≤ n.choose 2 := by
  let P := (ordinaryRows F).card
  let X := (rootedLargeCrooked F c).card
  let G := (nonunitRows F).card
  let Y := (crookedOff F c).card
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
  have hc' := (mem_shortCore.mp hc).1
  have hmin (A) (ha : A ∈ F) (ho' : c ∉ A) : s ≤ A.card := by
    have h := mt ((mem_shortCore.mp hc).2 A ha) ho'
    omega
  have hX : X + s.choose 2 ≤ s*(n-2) := by
    have h := rooted_contact hF hc' hw ho
    rw [hsize] at h
    have hsub' : rootedLargeCrooked F c ⊆ rootedMembers (crookedMembers F) c :=
      fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
    exact (Nat.add_le_add_right (card_le_card hsub') _).trans h
  have hy := omitter_charge hn hF hc (by omega)
  exact Few.few_nat (P := P) (X := X) (G := G) (Y := Y) hn hl hu ht (mem_Icc.mp hc').1 hz
    (nonunit_arm hn hF hc hl hu) hX (joint_intervals hF hc' hp hz (by omega : 1 ≤ s) hmin)
    (quarter_budget hn hF ht.le hy) hcard (joint_budget hn hF hc hfew ht.le)

theorem few_intermediate (hn : 820 ≤ n) (hF : Admissible n F)
    (hc : c ∈ shortCore n F (s-1)) (hfew : (shortRows F).card ≤ n-1)
    (hw : W ∈ F) (ho : c ∉ W) (hsize : W.card = s)
    (ht : 5*n < 2*s^2) (hl : 77*n < 1000*s) (hu : 10*s < 3*n) :
    F.card ≤ n.choose 2 := by
  obtain ⟨hc',hm⟩ := mem_shortCore.mp hc
  have hmin (A) (ha : A ∈ F) (he : c ∉ A) : s ≤ A.card := by
    have h := mt (hm A ha) he
    omega
  obtain ⟨v,hv,hp⟩ := span_pivot hF
  rcases le_total c v with h|h
  · obtain ⟨Z,rfl⟩ := Nat.exists_eq_add_of_le h
    exact few_oriented hn hF hc hfew hw ho hsize ht hl hu hp (mem_Icc.mp hv).2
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
  exact few_oriented hn (reflected_admissible hF) hcg hshort
    (mem_image.mpr ⟨W,hw,rfl⟩) (mt (reflect_mem_iff_ground (ground hw) hc').mp ho)
    ((reflect_card_on_ground (ground hw)).trans hsize) ht hl hu hp' hz

/-- No strict counterexample with a large shortest omitter at the center. -/
theorem large_upper (hn : 820 ≤ n) (hF : Admissible n F)
    (hc : c ∈ shortCore n F (s-1))
    (hw : W ∈ F) (ho : c ∉ W) (hsize : W.card = s)
    (hs : 729*n ≤ 400*s^2) : F.card ≤ n.choose 2 + 1 := by
  rcases le_or_gt (shortRows F).card (n-1) with hfew|hd
  · suffices F.card ≤ n.choose 2 by omega
    rcases le_or_gt (2*s^2) (5*n) with h|h
    · exact few_middle hn hF hfew hc hw ho hsize hs h
    rcases le_or_gt (1000*s) (77*n) with h'|h'
    · exact few_range hn hF hfew (mem_shortCore.mp hc).1 hw ho hsize h.le h'
        (omitter_charge hn hF hc hs)
    rcases lt_or_ge (10*s) (3*n) with h''|h''
    · exact few_intermediate hn hF hc hfew hw ho hsize h h' h''
    · exact few_high hn hF hc h'' hfew
  · exact Reference.dense_upper hn hF hd

theorem small_only (hn : 820 ≤ n) (hF : Admissible n F) (hbig : n.choose 2+1 < F.card) :
    ∃ r s c W, 6 < r ∧ r ≤ s ∧ 400*s^2 < 729*n ∧
      (shortCore n F r).card ≤ 1 ∧ (∀ j < r, 1 < (shortCore n F j).card) ∧
      shortCore n F s = ∅ ∧ c ∈ shortCore n F (s-1) ∧
      W ∈ F ∧ c ∉ W ∧ W.card = s ∧ (∀ A ∈ F, 3 ≤ A.card) ∧
      (shortRows F).card ≤ 1 ∧
      PriceTests n r (n-2) F ∧ PriceTests n s (contactBudget n s) F := by
  obtain ⟨r,s,c,W,_,hrs,_,hr,hfirst,he,hc,hw,ho,hsize,_,hp,hq,h⟩ := residual hn hF hbig
  rcases h with ⟨hl,hr',ha,hf⟩|h
  · exact ⟨r,s,c,W,hr',hrs,hl,hr,hfirst,he,hc,hw,ho,hsize,ha,hf,hp,hq⟩
  exact (not_le_of_gt hbig (large_upper hn hF hc hw ho hsize h.1)).elim

#print axioms few_oriented
#print axioms few_intermediate
#print axioms large_upper
#print axioms small_only
end Erdos272.Nonstarred.Cutoff820.AllOrders
