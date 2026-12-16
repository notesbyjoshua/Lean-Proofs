import Nonstarred.NearStarLean.RootedBudget
import Mathlib.Data.Finset.Prod

namespace Erdos272.Nonstarred

open Finset

def intervalBox (a l r b : ℕ) : Finset (ℕ × ℕ) := Icc a l ×ˢ Icc r b

noncomputable def reservedEndpoints (a l r b : ℕ)
    (I : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  (intervalBox a l r b).filter fun p => p.1 < l ∧ r < p.2 ∧ ∃ q ∈ I, p.1 < q.1 ∧ q.2 < p.2

theorem reserved_endpoint_count {a l r b : ℕ} {I Z : Finset (ℕ × ℕ)}
    (hI : I ⊆ intervalBox a l r b) (hZ : Z ⊆ reservedEndpoints a l r b I)
    (hd : Disjoint I Z) :
    I.card + Z.card ≤ (reservedEndpoints a l r b I).card + ((l-a)+(b-r)+1) := by
  classical
  let Q := reservedEndpoints a l r b I
  let U := I ∪ Z
  have hU : U ⊆ intervalBox a l r b :=
    union_subset hI (hZ.trans (filter_subset _ _))
  have hS : (U \ Q).card ≤ (Icc (a+r) (l+b)).card := by
    refine card_le_card_of_injOn (fun p => p.1+p.2) ?_ ?_
    · intro p hp
      have ⟨h1,h2⟩ := mem_product.mp (hU (mem_sdiff.mp hp).1)
      have ⟨ha,hl⟩ := mem_Icc.mp h1
      have ⟨hr,hb⟩ := mem_Icc.mp h2
      change p.1+p.2 ∈ Icc (a+r) (l+b)
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro p hp q hq he
      have ⟨hpU,hpQ⟩ := mem_sdiff.mp hp
      have ⟨hqU,hqQ⟩ := mem_sdiff.mp hq
      have hpI : p ∈ I := (mem_union.mp hpU).resolve_right fun h => hpQ (hZ h)
      have hqI : q ∈ I := (mem_union.mp hqU).resolve_right fun h => hqQ (hZ h)
      change p.1+p.2 = q.1+q.2 at he
      have cut {x y : ℕ × ℕ} (hx : x ∈ I) (hy : y ∈ I)
          (hxy : x.1 < y.1) (hyx : y.2 < x.2) : x ∈ Q := by
        have ⟨hyL,hyR⟩ := mem_product.mp (hI hy)
        exact mem_filter.mpr ⟨hI hx, hxy.trans_le (mem_Icc.mp hyL).2,
          (mem_Icc.mp hyR).1.trans_lt hyx, y,hy,hxy,hyx⟩
      have he₁ : p.1 = q.1 := by
        rcases lt_trichotomy p.1 q.1 with h | h | h
        · exact (hpQ (cut hpI hqI h (by omega))).elim
        · exact h
        · exact (hqQ (cut hqI hpI h (by omega))).elim
      exact Prod.ext he₁ (by omega)
  have he : (U \ Q) ∪ (U ∩ Q) = U := by
    ext x
    simp only [mem_union, mem_sdiff, mem_inter]
    tauto
  have hd' : Disjoint (U \ Q) (U ∩ Q) := by
    rw [disjoint_left]
    intro x hx hy
    exact (mem_sdiff.mp hx).2 (mem_inter.mp hy).2
  have hsplit : (U \ Q).card + (U ∩ Q).card = U.card := by
    rw [← card_union_of_disjoint hd', he]
  have hcap := card_le_card (inter_subset_right : U ∩ Q ⊆ Q)
  have hcard : U.card = I.card + Z.card := card_union_of_disjoint hd
  rw [Nat.card_Icc] at hS
  change I.card + Z.card ≤ Q.card + ((l-a)+(b-r)+1)
  omega

theorem reserved_triple_forbidden {n c a l r b : ℕ} {F : Finset (Finset ℕ)}
    {I : Finset (ℕ × ℕ)} (hF : Admissible n F)
    (hI : ∀ p ∈ I, Icc p.1 p.2 ∈ F ∧ c ∉ Icc p.1 p.2)
    {p : ℕ × ℕ} (hp : p ∈ reservedEndpoints a l r b I) :
    insert c ({p.1,p.2} : Finset ℕ) ∉ F := by
  classical
  obtain ⟨_, _, _, q,hq,hleft,hright⟩ := mem_filter.mp hp
  refine forbidden_root_triple_of_disjoint hF (hI q hq).1 (hI q hq).2 ?_
  rw [disjoint_left]
  intro x hx hxq
  obtain ⟨hxlo,hxhi⟩ := mem_Icc.mp hxq
  rcases mem_insert.mp hx with rfl | hx
  · omega
  · have := mem_singleton.mp hx
    omega

theorem reserved_endpoint_pairs {n c a l r b : ℕ} {I : Finset (ℕ × ℕ)}
    (hca : c < a) (hlr : l ≤ r) (hbn : b ≤ n) :
    let Q := (reservedEndpoints a l r b I).image fun p => ({p.1,p.2} : Finset ℕ)
    Q.card = (reservedEndpoints a l r b I).card ∧
      Q ⊆ (noncentralGround n c).powersetCard 2 := by
  classical
  have bounds {p : ℕ × ℕ} (hp : p ∈ reservedEndpoints a l r b I) :
      a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ b := by
    have ⟨hleft,hright⟩ := mem_product.mp (mem_filter.mp hp).1
    have ⟨h1,h2⟩ := mem_Icc.mp hleft
    have ⟨h3,h4⟩ := mem_Icc.mp hright
    have ⟨hcutL,hcutR,_⟩ := (mem_filter.mp hp).2
    exact ⟨h1,by omega,h4⟩
  dsimp
  constructor
  · apply card_image_of_injOn
    intro p hp q hq he
    change ({p.1,p.2} : Finset ℕ) = {q.1,q.2} at he
    have hP := (bounds hp).2.1
    have hQ := (bounds hq).2.1
    have h1 : p.1 ∈ ({q.1,q.2} : Finset ℕ) := he ▸ mem_insert_self p.1 {p.2}
    have h2 : p.2 ∈ ({q.1,q.2} : Finset ℕ) := he ▸ mem_insert_of_mem (mem_singleton_self p.2)
    have h3 : q.1 ∈ ({p.1,p.2} : Finset ℕ) := he.symm ▸ mem_insert_self q.1 {q.2}
    simp only [mem_insert, mem_singleton] at h1 h2 h3
    exact Prod.ext (by omega) (by omega)
  · intro S hS
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hS
    obtain ⟨h1,h2,h3⟩ := bounds hp
    refine mem_powersetCard.mpr ⟨?_, card_pair (ne_of_lt h2)⟩
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;>
      exact mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩


theorem nearStar_bound_from_reserve_budget {n c a l r b privateCount : ℕ}
    {F : Finset (Finset ℕ)} {I Z : Finset (ℕ × ℕ)} {Q : Finset (Finset ℕ)}
    (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hI : I ⊆ intervalBox a l r b) (hZ : Z ⊆ reservedEndpoints a l r b I)
    (hd : Disjoint I Z)
    (havoid : (F.filter fun B => c ∉ B).card ≤ I.card+privateCount)
    (homit : (l-a)+(b-r)+privateCount ≤ (omittedPoints n F c).card)
    (hQ : Q ⊆ (noncentralGround n c).powersetCard 2)
    (hforbid : ∀ S ∈ Q, insert c S ∉ F)
    (hcapacity : (rootedLarge F c).card + (reservedEndpoints a l r b I).card ≤
      Q.card + Z.card) : F.card ≤ n.choose 2+1 := by
  have hroot := rooted_pair_slot_count hF hc hQ hforbid
  have hsum := reserved_endpoint_count hI hZ hd
  have hsplit : (rootedMembers F c).card + (F.filter fun B => c ∉ B).card = F.card :=
    filter_card_add_filter_neg_card_eq_card (fun B => c ∈ B)
  omega

#print axioms nearStar_bound_from_reserve_budget
#print axioms reserved_endpoint_count
#print axioms reserved_triple_forbidden
#print axioms reserved_endpoint_pairs

end Erdos272.Nonstarred
