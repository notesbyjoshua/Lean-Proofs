import Nonstarred.Cutoff820.AllOrders.Deficiencies
namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

variable {A U : Finset ℕ} {n c x y u v : ℕ} {F : Finset (Finset ℕ)}

theorem next_not_enclosed (hF : Admissible n F) (ha : A ∈ F) (h : NextSite A u v) :
    ({u,v} : Finset ℕ) ∉ enclosures F U c := by
  intro he
  obtain ⟨_,s,t,a,b,eq,hi,hs,ht⟩ := mem_filter.mp he
  obtain ⟨z,hz⟩ := admissible_members_meet hF ha hi.1
  obtain ⟨hz,hz'⟩ := mem_inter.mp hz
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hz'
  have hu : s ∈ ({u,v} : Finset ℕ) := by rw [eq]; simp
  have hv : t ∈ ({u,v} : Finset ℕ) := by rw [eq]; simp
  simp only [mem_insert,mem_singleton] at hu hv
  have := h.lt
  have := h.gap z hz (by omega)
  omega

theorem trace_deficiency (h : NextSite A u v)
    (ht : NonemptyAP (A ∩ Icc x y)) (hx : x ∈ A ∩ Icc x y) (hy : y ∈ A ∩ Icc x y)
    (hu : u ∈ Icc x y) (hv : v ∈ Icc x y)
    (he : ({x,y} : Finset ℕ) ∈ deficiencies A c) :
    ({u,v} : Finset ℕ) ∈ deficiencies A c := by
  have sub : A ∩ Icc x y ⊆ chainAt A u v := by
    intro z hz
    exact h.cover inter_subset_left ht (insert_subset (mem_inter.mpr ⟨h.left,hu⟩)
      (insert_subset (mem_inter.mpr ⟨h.right,hv⟩) (singleton_subset_iff.mpr hz)))
  have hn : c ∉ chainAt A u v := by
    intro hc
    exact (mem_filter.mp (mem_filter.mp he).2).2 _ (filter_subset _ _) h.chain_ap
      (insert_subset hc (insert_subset (sub hx) (singleton_subset_iff.mpr (sub hy))))
  have hne (z) (hz : z ∈ ({u,v} : Finset ℕ)) : z ≠ c :=
    fun eq => hn (eq ▸ h.ends hz)
  have hc := (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp he).2).1).1 (mem_insert_self _ _)
  have hh := h.intrinsic (mem_sdiff.mpr ⟨hc,hn⟩)
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset
    (mem_erase.mpr ⟨hne u (by simp),h.left⟩)
    (singleton_subset_iff.mpr (mem_erase.mpr ⟨hne v (by simp),h.right⟩)),card_pair h.lt.ne⟩,?_⟩
  rwa [show insert c ({u,v} : Finset ℕ) = {u,v,c} by ext; simp; tauto]

theorem enclosure_compensation (hF : Admissible n F) (ha : A ∈ F)
    (he : ({x,y} : Finset ℕ) ∈ deficiencies A c) (hxy : x < y)
    (hq : ({x,y} : Finset ℕ) ∈ enclosures F U c) (hi : Icc x y ∈ F) :
    2 ≤ (deficiencies A c \ enclosures F U c).card := by
  obtain ⟨_,s,t,a,b,eq,ho,h₁,h₂⟩ := mem_filter.mp hq
  obtain ⟨z,hz⟩ := admissible_members_meet hF ha ho.1
  obtain ⟨hz,hz'⟩ := mem_inter.mp hz
  obtain ⟨hl,hr⟩ := mem_Icc.mp hz'
  have hxs : s ∈ ({x,y} : Finset ℕ) := by rw [eq]; simp
  have hyt : t ∈ ({x,y} : Finset ℕ) := by rw [eq]; simp
  simp only [mem_insert,mem_singleton] at hxs hyt
  have hxz : x < z := by omega
  have hzy : z < y := by omega
  have sub := (mem_powersetCard.mp (mem_filter.mp he).1).1
  have hx : x ∈ A := (mem_erase.mp (sub (by simp))).2
  have hy : y ∈ A := (mem_erase.mp (sub (by simp))).2
  have hne : A ≠ Icc x y := by
    intro e
    have hap : NonemptyAP (Icc x y) := by
      refine ⟨x,1,y-x+1,by decide,by omega,?_⟩
      intro i
      simp only [mem_Icc,mul_one]
      constructor
      · intro h; exact ⟨i-x,by omega,by omega⟩
      · rintro ⟨j,hj,rfl⟩; omega
    have ht := (mem_filter.mp he).2
    exact (mem_filter.mp ht).2 A (Subset.refl _) (e.symm ▸ hap)
      (mem_powersetCard.mp (mem_filter.mp ht).1).1
  have ht := hF.1.1.2 A ha _ hi hne
  obtain ⟨u,hu⟩ := next_exists hx hz hxz
  obtain ⟨v,hv⟩ := next_exists hz hy hzy
  have hu' := hu.gap z hz hxz
  have hv' := hv.gap y hy hzy
  have hxu := hu.lt
  have hzv := hv.lt
  have left := mem_inter.mpr (show x ∈ A ∧ x ∈ Icc x y from ⟨hx,mem_Icc.mpr (by omega)⟩)
  have right := mem_inter.mpr (show y ∈ A ∧ y ∈ Icc x y from ⟨hy,mem_Icc.mpr (by omega)⟩)
  apply one_lt_card.mpr
  refine ⟨{x,u},mem_sdiff.mpr ⟨trace_deficiency hu ht left right (mem_Icc.mpr (by omega))
    (mem_Icc.mpr (by omega)) he,next_not_enclosed hF ha hu⟩,
    {z,v},mem_sdiff.mpr ⟨trace_deficiency hv ht left right (mem_Icc.mpr (by omega))
    (mem_Icc.mpr (by omega)) he,next_not_enclosed hF ha hv⟩,?_⟩
  intro e
  have hx' : x ∈ ({z,v} : Finset ℕ) := by rw [← e]; simp
  simp only [mem_insert,mem_singleton] at hx'
  omega

#print axioms enclosure_compensation
end Erdos272.Nonstarred.Cutoff820.AllOrders
