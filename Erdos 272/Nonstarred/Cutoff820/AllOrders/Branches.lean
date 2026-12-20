import Nonstarred.Cutoff820.AllOrders.Geometry
import Nonstarred.Cutoff820.AllOrders.PricePartitions
import Nonstarred.Cutoff820.CoreThreshold.StrictThresholds

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

variable {n r s c : ℕ} {F : Finset (Finset ℕ)}

theorem row_min (hF : Admissible n F) (A) (ha : A ∈ F) : 2 ≤ A.card := by
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr (hF.1.2 A ha)
  obtain ⟨B,hb,hx'⟩ := hF.2 x
  obtain ⟨y,hy⟩ := admissible_members_meet hF ha hb
  obtain ⟨hy,hy'⟩ := mem_inter.mp hy
  exact one_lt_card.mpr ⟨x,hx,y,hy,fun h => hx' (h.symm ▸ hy')⟩

def shortRows (F : Finset (Finset ℕ)) := F.filter (fun A => A.card ≤ 3)

theorem short_rows_bound (hF : Admissible n F) (hc : c ∈ shortCore n F 3) :
    let V := noncentralGround n c
    (shortRows F).card ≤ (pairSites F V c).card + (edges F V c).card := by
  intro V
  let P := (pairSites F V c).image (fun x => ({c,x} : Finset ℕ))
  let T := (edges F V c).image (insert c)
  have hsub : shortRows F ⊆ P ∪ T := by
    intro A ha
    obtain ⟨ha,hsize⟩ := mem_filter.mp ha
    have hca := (mem_shortCore.mp hc).2 A ha hsize
    have he := card_erase_of_mem hca
    have hlow := row_min hF A ha
    have hu : A.erase c ⊆ V := by
      intro t ht
      obtain ⟨ht,h⟩ := mem_erase.mp ht
      exact mem_erase.mpr ⟨ht,mem_Icc.mpr (hF.1.1.1 A ha t h)⟩
    by_cases h : (A.erase c).card = 1
    · obtain ⟨x,hx⟩ := card_eq_one.mp h
      have eq : ({c,x} : Finset ℕ) = A := by rw [← hx,insert_erase hca]
      exact mem_union_left _ (mem_image.mpr ⟨x,mem_filter.mpr
        ⟨hu (by rw [hx]; simp),by rwa [eq]⟩,eq⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨A.erase c,mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨hu,by omega⟩,by rwa [insert_erase hca]⟩,insert_erase hca⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))

/-- Both price partitions and the remaining short-row split for any violation. -/
theorem counterexample_prices (hn : 820 ≤ n) (hF : Admissible n F)
    (hbig : n.choose 2+1 < F.card) :
    ∃ r s c, 2 ≤ r ∧ r ≤ s ∧ 6 < s ∧ s + (3*n+2)/10 < n ∧
      (shortCore n F r).card ≤ 1 ∧ shortCore n F s = ∅ ∧ c ∈ shortCore n F (s-1) ∧
      (∃ B ∈ F, c ∉ B ∧ B.card = s) ∧
      (∀ j, priceTable n r j * (crookedMembers F).card ≤
        priceBudget n r j (n-2) F ((crookedMembers F).filter (fun A => A.card < r))) ∧
      (∀ j, priceTable n s j * (crookedMembers F).card ≤
        priceBudget n s j (contactBudget n s) F (rootedMembers (crookedMembers F) c)) ∧
      ((shortRows F).card ≤ n-1 ∨
        let V := noncentralGround n c
        200*(n.choose 2+1) + 261*V.card + 200*((pairSites F V c).card+
          (crookedOff F c).card) + 28*(enclosures F V c).card <
          200*F.card + 28*(missing V (edges F V c)).card) := by
  obtain ⟨r,s,c,hrs,hs,hu,hr,hfirst,he,hc,⟨B,hb,hcb,hsize⟩,_⟩ :=
    strict_thresholds hn hF hbig
  have hr2 : 2 ≤ r := by
    by_contra! h
    have sub : Icc 1 n ⊆ shortCore n F r := by
      intro t ht
      exact mem_shortCore.mpr ⟨ht,fun A ha hl => by have := row_min hF A ha; omega⟩
    have hle := (card_le_card sub).trans hr
    rw [Nat.card_Icc,Nat.add_sub_cancel] at hle
    omega
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (hfirst (r-1) (by omega))
  have hmin (A) (ha : A ∈ F) (hnot : c ∉ A) : B.card ≤ A.card := by
    by_contra! h
    exact hnot ((mem_shortCore.mp hc).2 A ha (by omega))
  refine ⟨r,s,c,hr2,hrs,hs,hu,hr,he,hc,⟨B,hb,hcb,hsize⟩,?_,?_,?_⟩
  · intro j
    exact pair_partition hF hr2 hxy (fun A ha hl =>
      ⟨(mem_shortCore.mp hx).2 A ha (by omega),(mem_shortCore.mp hy).2 A ha (by omega)⟩) j
  · intro j
    rw [← hsize]
    exact root_partition hF (mem_shortCore.mp hc).1 hb hcb (by omega) hmin j
  · by_cases h : (shortRows F).card ≤ n-1
    · exact Or.inl h
    right
    have hd := lt_of_lt_of_le (lt_of_not_ge h)
      (short_rows_bound hF (shortCore_antitone (by omega : 3 ≤ s-1) hc))
    exact lt_of_not_ge fun price => (not_lt_of_ge hbig.le)
      (geometric_last_branch hn hF (mem_shortCore.mp hc).1 hb hcb (by omega) hd price)

#print axioms counterexample_prices
end Erdos272.Nonstarred.Cutoff820.AllOrders
