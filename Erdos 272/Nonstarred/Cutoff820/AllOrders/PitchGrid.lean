import Nonstarred.Cutoff820.AllOrders.PrimitiveBound
namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Primitive
open Finset

abbrev Grid := Finset (ℕ × ℕ)

def strict (a : ℕ) := (box a a).filter (fun p => p.1 < p.2)
def side (a : ℕ) := (strict a).erase (1,2)
def mixed (a b : ℕ) := (box a b).erase (1,1)
def slots (a b w : ℕ) := (Icc 0 a ×ˢ Icc w b).filter (fun p => 3 ≤ p.1 + p.2)
def reaches (G : Grid) (p : ℕ × ℕ) := ∃ q ∈ G, p.1 ≤ q.1 ∧ p.2 ≤ q.2

open scoped Classical in
noncomputable def touched (a b : ℕ) (G : Grid) := (mixed a b).filter (reaches G)

theorem half_box (a : ℕ) : (box a a).card / 2 ≤ (strict a).card := by
  have hs : box a a ⊆ insert (1,1) (strict a ∪ (strict a).image Prod.swap) := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hc⟩ := mem_filter.mp h
    change Nat.Coprime x y at hc
    rcases lt_trichotomy x y with hl|he|hg
    · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨h,hl⟩))
    · subst y
      have heq : Nat.gcd x x = 1 := hc
      rw [Nat.gcd_self] at heq
      subst x
      exact mem_insert_self _ _
    · have h' : (y,x) ∈ box a a := mem_filter.mpr
        ⟨mem_product.mpr (mem_product.mp hx).symm,hc.symm⟩
      exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr
        ⟨(y,x),mem_filter.mpr ⟨h',hg⟩,rfl⟩))
  have h := (card_le_card hs).trans (card_insert_le _ _)
  have h₁ := card_union_le (strict a) ((strict a).image Prod.swap)
  have h₂ : ((strict a).image Prod.swap).card ≤ (strict a).card := card_image_le
  omega

theorem side_count (a : ℕ) : (box a a).card / 2 ≤ (side a).card + if 2 ≤ a then 1 else 0 := by
  have h := half_box a
  unfold side
  by_cases hp : (1,2) ∈ strict a
  · have ha : 2 ≤ a :=
      (mem_Ioc.mp (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).2).2
    rw [if_pos ha,card_erase_of_mem hp]
    omega
  · rw [erase_eq_of_not_mem hp]
    omega

theorem mixed_count (a b : ℕ) : (box a b).card ≤ (mixed a b).card + if 0 < a*b then 1 else 0 := by
  unfold mixed
  by_cases hp : (1,1) ∈ box a b
  · obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hp).1
    have ha : 0 < a := (mem_Ioc.mp hx).2
    have hb : 0 < b := (mem_Ioc.mp hy).2
    rw [if_pos (Nat.mul_pos ha hb),card_erase_of_mem hp]
    omega
  · rw [erase_eq_of_not_mem hp]
    omega

/-- An extreme left row covers every mixed pair below the pivot. An uncovered
pair therefore indexes its own absent slot. -/
theorem hole_injection {a b w : ℕ} {G : Grid} (hg : G ⊆ slots a b w)
    (ha : ∃ y, (a,y) ∈ G) :
    (mixed a b).card + G.card ≤ (touched a b G).card + (slots a b w).card := by
  classical
  have hs : mixed a b \ touched a b G ⊆ slots a b w \ G := by
    rintro ⟨x,y⟩ h
    obtain ⟨hm,hn⟩ := mem_sdiff.mp h
    have hh : ¬ reaches G (x,y) := fun he => hn (mem_filter.mpr ⟨hm,he⟩)
    obtain ⟨hne,hb⟩ := mem_erase.mp hm
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hb).1
    change x ∈ Ioc 0 a at hx
    change y ∈ Ioc 0 b at hy
    obtain ⟨hx,hx'⟩ := mem_Ioc.mp hx
    obtain ⟨hy,hy'⟩ := mem_Ioc.mp hy
    obtain ⟨v,hv⟩ := ha
    have hw : w ≤ v := (mem_Icc.mp (mem_product.mp (mem_filter.mp (hg hv)).1).2).1
    have hvy : v < y := lt_of_not_ge fun h' => hh ⟨(a,v),hv,hx',h'⟩
    have hxy : 3 ≤ x+y := by
      by_contra! h'
      exact hne (Prod.ext (show x = 1 by omega) (show y = 1 by omega))
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_Icc.mpr ⟨Nat.zero_le _,hx'⟩,mem_Icc.mpr ⟨hw.trans hvy.le,hy'⟩⟩,hxy⟩,
      fun he => hh ⟨(x,y),he,le_rfl,le_rfl⟩⟩
  have ht : touched a b G ⊆ mixed a b := filter_subset _ _
  have := card_le_card hs
  have := card_sdiff_add_card_eq_card ht
  have := card_sdiff_add_card_eq_card hg
  omega

#print axioms side_count
#print axioms hole_injection
end Erdos272.Nonstarred.Cutoff820.AllOrders.Primitive
