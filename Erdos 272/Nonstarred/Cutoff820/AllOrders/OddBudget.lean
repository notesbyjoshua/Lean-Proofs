import Nonstarred.Cutoff820.AllOrders.OddContact
import Nonstarred.Cutoff820.AllOrders.FamilyPitch
namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical
variable {n c : ℕ} {W : Finset ℕ} {F Q : Finset (Finset ℕ)}

variable {C : Finset (Finset ℕ)}

/-- We charge every deficiency t, with another 100−2t on each non-even pair.
The same arithmetic reserves this extra discount on the even-even stock. -/
theorem odd_budget {t : ℕ} (ht : t ≤ 50) (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hw : W ∈ F) (ho : ∀ z ∈ W, ¬ 2 ∣ gapSize c z)
    (hC : C ⊆ crookedMembers F) (hs : ∀ A ∈ C, 4 ≤ A.card)
    (hr : ∀ A ∈ C, c ∈ A) (hq : Q ⊆ enclosures F (noncentralGround n c) c)
    (hpos : ∀ e ∈ Q, ∀ x ∈ e, c < x) :
    let M := missing (noncentralGround n c) (edges F (noncentralGround n c) c) \ Q
    let E := M.filter (EvenPair c)
    100*C.card + (100-t)*(coveredPairs n c F \ (Q ∪ E)).card + (100-2*t)*E.card ≤
      (100-t)*M.card + t*(3*(n-1)/4) + 100*(absentEnclosures F Q).card := by
  intro M E
  let H := absentEnclosures F Q
  have hf : C ⊆ F := hC.trans (filter_subset _ _)
  have bound : (C.sigma fun A => deficiencies A c ∩ H).card ≤ H.card := by
    apply card_le_card_of_injOn (fun p : Σ _ : Finset ℕ, Finset ℕ => p.2)
    · intro p hp
      exact (mem_inter.mp (mem_sigma.mp hp).2).2
    · rintro ⟨A,e⟩ hp ⟨B,f⟩ ht eq
      change e = f at eq
      subst f
      obtain ⟨ha,he⟩ := mem_sigma.mp hp
      obtain ⟨hb,hb'⟩ := mem_sigma.mp ht
      have heq : A = B := intrinsic_private hF (hf ha) (hf hb)
        (mem_filter.mp (mem_inter.mp he).1).2
        (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp (mem_inter.mp hb').1).2).1).1
      subst B
      rfl
  rw [card_sigma] at bound
  have cost (A) (ha : A ∈ C) :
      100 ≤ t*(deficiencies A c \ Q).card +
        (100-2*t)*(deficiencies A c \ (Q ∪ E)).card +
        t*(if (deficiencies A c).card = 1 then 1 else 0) +
        100*(deficiencies A c ∩ H).card := by
    by_cases he : (deficiencies A c ∩ H).Nonempty
    · have := card_pos.mpr he
      omega
    obtain ⟨e,he',hne⟩ := (odd_payment hF hw ho (hC ha) (hr _ ha) hq hpos).resolve_left he
    obtain ⟨he₁,he₂⟩ := mem_sdiff.mp he'
    have h₁ : 1 ≤ (deficiencies A c \ (Q ∪ E)).card := card_pos.mpr
      ⟨e,mem_sdiff.mpr ⟨he₁,fun h => hne (mem_filter.mp ((mem_union.mp h).resolve_left he₂)).2⟩⟩
    have h₂ := Nat.mul_le_mul_left (100-2*t) h₁
    rw [mul_one] at h₂
    split
    · have hd : 1 ≤ (deficiencies A c \ Q).card :=
        h₁.trans (card_le_card (sdiff_subset_sdiff (Subset.refl _) subset_union_left))
      have := Nat.mul_le_mul_left t hd
      rw [mul_one] at this ⊢
      omega
    · next hnot =>
      have hd : 2 ≤ (deficiencies A c \ Q).card := by
        by_cases hm : (deficiencies A c ∩ Q).Nonempty
        · obtain ⟨f,hfmem⟩ := hm
          obtain ⟨hf',hq'⟩ := mem_inter.mp hfmem
          have hab : f ∉ H := fun h => he ⟨f,mem_inter.mpr ⟨hf',h⟩⟩
          obtain ⟨a,b,hab',rfl,hi⟩ := not_not.mp (fun h => hab (mem_filter.mpr ⟨hq',h⟩) :
            ¬ ¬ ∃ a b : ℕ, a < b ∧ f = {a,b} ∧ Icc a b ∈ F)
          exact (enclosure_compensation hF (hf ha) hf' hab' (hq hq') hi).trans
            (card_le_card (sdiff_subset_sdiff (Subset.refl _) hq))
        · have eq : deficiencies A c \ Q = deficiencies A c := by
            ext f
            exact ⟨fun h => (mem_sdiff.mp h).1,fun h =>
              mem_sdiff.mpr ⟨h,fun h' => hm ⟨f,mem_inter.mpr ⟨h,h'⟩⟩⟩⟩
          rw [eq]
          have := card_pos.mpr (show (deficiencies A c).Nonempty from ⟨e,he₁⟩)
          omega
      have := Nat.mul_le_mul_left t hd
      omega
  have h := sum_le_sum cost
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← mul_sum,← mul_sum,← mul_sum,← mul_sum,sum_boole,Nat.cast_id] at h
  have h₁ := Nat.mul_le_mul_left t (outside_stock (c := c) Q hF hC hs)
  have h₂ := Nat.mul_le_mul_left (100-2*t) (outside_stock (c := c) (Q ∪ E) hF hC hs)
  rw [Nat.mul_add] at h₁ h₂
  have h₃ := single_bound hF hc hC hs hr
  have h₄ := Nat.mul_le_mul_left t (show (singles C c).card ≤ 3*(n-1)/4 by omega)
  unfold singles at h₄
  have h₅ := Nat.mul_le_mul_left t (card_le_card
    (show coveredPairs n c F \ (Q ∪ E) ⊆ coveredPairs n c F \ Q from
      sdiff_subset_sdiff (Subset.refl _) subset_union_left))
  have h₆ := congrArg (fun k => (100-2*t)*k)
    (card_sdiff_add_card_eq_card (show E ⊆ M from filter_subset _ _))
  dsimp only at h₆
  rw [Nat.mul_add] at h₆
  have heq : missing (noncentralGround n c) (edges F (noncentralGround n c) c) \ (Q ∪ E) =
      M \ E := by ext e; simp only [M,mem_sdiff,mem_union]; tauto
  rw [heq] at h₂
  change _ ≤ t*M.card at h₁
  have split_cost (k : ℕ) : (100-t)*k = t*k + (100-2*t)*k := by
    rw [← Nat.add_mul,show t+(100-2*t) = 100-t by omega]
  rw [split_cost,split_cost M.card]
  unfold H at bound h
  omega

#print axioms odd_budget

namespace Primitive
variable {d Z : ℕ}

/-- A catalogue slot with two even distances would have even pitch, and
its entire progression would then miss the odd omitter. -/
theorem slot_odd (hF : Admissible n F) (hw : W ∈ F)
    (ho : ∀ t ∈ W, ¬ 2 ∣ gapSize c t) (hd : 0 < d) {z : ℤ × ℤ}
    (hz : z ∈ apSlots n c F d) : ¬ EvenPair c (affinePair c d z) := by
  intro he
  obtain ⟨hb,hx,hy,_⟩ := apSlot_realized hd hz
  have hg : Int.gcd ((affinePoint c d z.1 : ℤ)-c) ((affinePoint c d z.2 : ℤ)-c) = d := by
    rw [hx,hy,add_sub_cancel_left,add_sub_cancel_left,Int.gcd_mul_left,Int.natAbs_natCast]
    change d * (z.1.natAbs.gcd z.2.natAbs) = d
    rw [show z.1.natAbs.gcd z.2.natAbs = 1 from hb.2.2.2.1, Nat.mul_one]
  have div (x) (hm : x ∈ affinePair c d z) : 2 ∣ ((x : ℤ)-c).natAbs := by
    rw [show ((x : ℤ)-c).natAbs = gapSize c x by unfold gapSize; omega]
    exact he x hm
  have hdiv : 2 ∣ d := by
    conv_rhs => rw [← hg]
    exact Nat.dvd_gcd (div _ (mem_insert_self _ _)) (div _ (mem_insert_of_mem (mem_singleton_self _)))
  obtain ⟨p,hp,_⟩ := mem_biUnion.mp hz
  obtain ⟨_,_,hc,ha⟩ := mem_filter.mp hp
  obtain ⟨t,ht⟩ := admissible_members_meet hF ha hw
  obtain ⟨hm,ht⟩ := mem_inter.mp ht
  obtain ⟨i,_,hi⟩ := mem_image.mp hm
  have h₁ := dvd_mul_of_dvd_right hdiv i
  have h₂ := dvd_mul_of_dvd_right hdiv p.1
  apply ho t ht
  unfold gapSize
  omega

theorem odd_packing (hF : Admissible n F) (hw : W ∈ F)
    (ho : ∀ t ∈ W, ¬ 2 ∣ gapSize c t) (hq : PivotEnclosures F Q c Z)
    {E : Finset (Finset ℕ)} (heven : ∀ e ∈ E, EvenPair c e) :
    (∑ d ∈ apSteps n, (usable (cutIndex Z d) (apSlots n c F d)).card) ≤
    (coveredPairs n c F \ (Q ∪ E)).card := by
  rw [← card_sigma]
  apply card_le_card_of_injOn (fun p : Σ _ : ℕ, ℤ × ℤ => affinePair c p.1 p.2)
  · rintro ⟨d,z⟩ hp
    obtain ⟨hd,hz⟩ := mem_sigma.mp hp
    have hm : affinePair c d z ∈ globalAPCharges n c F :=
      mem_image.mpr ⟨⟨d,z⟩,mem_sigma.mpr ⟨hd,(mem_filter.mp hz).1⟩,rfl⟩
    obtain ⟨he,_,hn,A,ha,hap,hsub⟩ := globalAPCharge_spec hF hm
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨he,?_⟩,
      A,(mem_filter.mp (mem_filter.mp ha).1).1,hap,hsub⟩,?_⟩
    · exact fun h => hn (mem_filter.mp h).2
    · intro h
      rcases mem_union.mp h with h|h
      · exact no_enclosure hF (mem_Icc.mp hd).1 hq hz h
      · exact slot_odd hF hw ho (mem_Icc.mp hd).1 (mem_filter.mp hz).1 (heven _ h)
  · apply (globalAPCharges_injOn (c := c) hF).mono
    intro p hp
    obtain ⟨hd,hz⟩ := mem_sigma.mp hp
    exact mem_sigma.mpr ⟨hd,(mem_filter.mp hz).1⟩

#print axioms odd_packing
end Primitive
end Erdos272.Nonstarred.Cutoff820.AllOrders
