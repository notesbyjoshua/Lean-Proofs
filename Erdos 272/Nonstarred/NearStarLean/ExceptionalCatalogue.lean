import Nonstarred.NearStarLean.Exceptional
import Nonstarred.NearStarLean.RootedWitness
import Nonstarred.NearStarLean.Fringe

namespace Erdos272.Nonstarred

open Finset

def DefectCharge (A : Finset ℕ) (c : ℕ) (S : Finset ℕ) : Prop :=
  c ∉ S ∧ ∃ x y z, insert c S = {x,y,z} ∧ DefectiveTriple A x y z

def reservePair (p : ℕ × ℕ) : Finset ℕ := {p.1,p.2}

private theorem ordered_defectCharge {A : Finset ℕ} {c u v : ℕ} (hcu : c < u) (huv : u < v)
    (h : DefectCharge A c {u,v}) : DefectiveTriple A c u v := by
  obtain ⟨_,x,y,z,he,ht⟩ := h
  have hxy := ht.1
  have hyz := ht.2.1
  have hx : x ∈ ({c,u,v} : Finset ℕ) := he.symm ▸ (by simp : x ∈ ({x,y,z} : Finset ℕ))
  have hy : y ∈ ({c,u,v} : Finset ℕ) := he.symm ▸ (by simp : y ∈ ({x,y,z} : Finset ℕ))
  have hz : z ∈ ({c,u,v} : Finset ℕ) := he.symm ▸ (by simp : z ∈ ({x,y,z} : Finset ℕ))
  simp only [mem_insert,mem_singleton] at hx hy hz
  have hxc : x = c := by omega
  have hyu : y = u := by omega
  have hzv : z = v := by omega
  rwa [hxc,hyu,hzv] at ht

private theorem defectCharge_of_sorted {A : Finset ℕ} {c u v : ℕ}
    (hc : c < u) (hu : u < v) (hcA : c ∈ A) (huA : u ∈ A) (hvA : v ∈ A)
    (hbad : ¬ tripleHull c u v ⊆ A) : DefectCharge A c {u,v} :=
  ⟨by simp [ne_of_lt hc,ne_of_lt (hc.trans hu)],c,u,v,rfl,hc,hu,hcA,huA,hvA,hbad⟩

private theorem reserve_order {a l r b : ℕ} {I : Finset (ℕ × ℕ)} {p : ℕ × ℕ}
    (hp : p ∈ reservedEndpoints a l r b I) (hlr : l ≤ r) :
    a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ b := by
  classical
  obtain ⟨hbox,h₁,h₂,_⟩ := mem_filter.mp hp
  obtain ⟨hl,hr⟩ := mem_product.mp hbox
  exact ⟨(mem_Icc.mp hl).1,by omega,(mem_Icc.mp hr).2⟩

private theorem ordered_pair_eq {x y u v : ℕ} (hxy : x < y) (huv : u < v)
    (he : ({x,y} : Finset ℕ) = {u,v}) : x = u ∧ y = v := by
  have hx : x ∈ ({u,v} : Finset ℕ) := he ▸ mem_insert_self _ _
  have hy : y ∈ ({u,v} : Finset ℕ) := he ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert,mem_singleton] at hx hy
  omega

theorem exceptional_position {n c a l r b : ℕ} {F : Finset (Finset ℕ)}
    {I : Finset (ℕ × ℕ)} {A : Finset ℕ}
    (hF : Admissible n F) (hca : c < a) (hlr : l ≤ r)
    (hI : ∀ q ∈ I, Icc q.1 q.2 ∈ F)
    (hA : A ∈ rootedLarge F c) (hNA : ¬ NonemptyAP A)
    (hexception : ∀ S, DefectCharge A c S → S ∈ (reservedEndpoints a l r b I).image reservePair) :
    ∃ p ∈ reservedEndpoints a l r b I,
      Icc p.1 p.2 ∉ F ∧ DefectiveTriple A c p.1 p.2 := by
  classical
  obtain ⟨hAF,hcA⟩ := mem_filter.mp (mem_filter.mp hA).1
  obtain ⟨x,y,z,ht,hcxyz⟩ := rooted_defective_triple hNA hcA
  let T : Finset ℕ := {x,y,z}
  have hcT : c ∈ T := by simpa [T] using hcxyz
  have hcharge : DefectCharge A c (T.erase c) := ⟨by simp,x,y,z,insert_erase hcT,ht⟩
  let R := (reservedEndpoints a l r b I).filter fun p => DefectCharge A c (reservePair p)
  have hR : R.Nonempty := by
    obtain ⟨p,hp,he⟩ := mem_image.mp (hexception _ hcharge)
    exact ⟨p,mem_filter.mpr ⟨hp,he.symm ▸ hcharge⟩⟩
  obtain ⟨p,hp,hmin⟩ := exists_min_image R (fun p => p.2-p.1) hR
  obtain ⟨hpR,hpD⟩ := mem_filter.mp hp
  obtain ⟨hpL,hpuv,hpB⟩ := reserve_order hpR hlr
  have hcpu := hca.trans_le hpL
  have hpT := ordered_defectCharge hcpu hpuv hpD
  have hsmall : ∀ w ∈ A, p.1 < w → w < p.2 → tripleHull c p.1 w ⊆ A := by
    intro w hw huw hwv
    apply Classical.byContradiction
    intro hbad
    have hd := defectCharge_of_sorted hcpu huw hcA hpT.2.2.2.1 hw hbad
    obtain ⟨q,hq,he⟩ := mem_image.mp (hexception _ hd)
    have hqo := (reserve_order hq hlr).2.1
    have hqe := ordered_pair_eq hqo huw he
    have ht := hmin q (mem_filter.mpr ⟨hq,he.symm ▸ hd⟩)
    change p.2-p.1 ≤ q.2-q.1 at ht
    omega
  obtain ⟨_,_,_,q,hq,hl,hr⟩ := mem_filter.mp hpR
  have hi : Icc q.1 q.2 ⊆ Ioo p.1 p.2 := by
    intro x hx
    exact mem_Ioo.mpr ⟨hl.trans_le (mem_Icc.mp hx).1,(mem_Icc.mp hx).2.trans_lt hr⟩
  exact ⟨p,hpR,exceptional_interval_missing_of_min_gap hF hAF (hI q hq) hcpu
    hcA hpT.2.2.2.1 hpT.2.2.2.2.1 hi hpT.2.2.2.2.2 hsmall,hpT⟩


noncomputable def exceptionalOwners (F : Finset (Finset ℕ)) (c : ℕ)
    (R : Finset (ℕ × ℕ)) : Finset (Finset ℕ) := by
  classical
  exact (rootedLarge F c).filter fun A =>
    ¬ NonemptyAP A ∧ ∀ S, DefectCharge A c S → S ∈ R.image reservePair

theorem exceptional_missing_count {n c a l r b : ℕ} {F : Finset (Finset ℕ)}
    {I : Finset (ℕ × ℕ)} (hF : Admissible n F) (hca : c < a) (hlr : l ≤ r)
    (hI : ∀ q ∈ I, Icc q.1 q.2 ∈ F) :
    ∃ Z ⊆ reservedEndpoints a l r b I,
      Disjoint I Z ∧ Z.card = (exceptionalOwners F c (reservedEndpoints a l r b I)).card := by
  classical
  let R := reservedEndpoints a l r b I
  let E := exceptionalOwners F c R
  have hex : ∀ A : Finset ℕ, ∃ p, A ∈ E →
      p ∈ R ∧ Icc p.1 p.2 ∉ F ∧ DefectiveTriple A c p.1 p.2 := by
    intro A
    by_cases hA : A ∈ E
    · obtain ⟨hA',hna,he⟩ := mem_filter.mp hA
      obtain ⟨p,hp⟩ := exceptional_position hF hca hlr hI hA' hna he
      exact ⟨p,fun _ => hp⟩
    · exact ⟨(0,0),fun h => (hA h).elim⟩
  choose pos hpos using hex
  refine ⟨E.image pos, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hq
    exact (hpos A hA).1
  · rw [disjoint_left]
    intro q hqI hq
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hq
    exact (hpos A hA).2.1 (hI _ hqI)
  · apply card_image_of_injOn
    intro A hA B hB he
    by_contra hne
    have hfA := (mem_filter.mp (mem_filter.mp (mem_filter.mp hA).1).1).1
    have hfB := (mem_filter.mp (mem_filter.mp (mem_filter.mp hB).1).1).1
    have hdef := (hpos A hA).2.2
    have hdef' := (hpos B hB).2.2
    rw [← he] at hdef'
    exact defectiveTriple_private hF.1.1 hfA hfB hne hdef
      ⟨hdef'.2.2.1,hdef'.2.2.2.1,hdef'.2.2.2.2.1⟩

noncomputable def largeNonAPs (F : Finset (Finset ℕ)) (c : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (rootedLarge F c).filter fun A => ¬ NonemptyAP A

theorem ordinary_private_charges {n c : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F) (R : Finset (ℕ × ℕ)) :
    ∃ Q ⊆ (noncentralGround n c).powersetCard 2,
      Q.card + (exceptionalOwners F c R).card =
        (largeNonAPs F c).card ∧
      Disjoint Q (R.image reservePair) ∧
      (∀ S ∈ Q, insert c S ∉ F ∧ ¬ NonemptyAP (insert c S)) ∧
      (∀ S ∈ Q, ∃ A ∈ rootedLarge F c, ¬ NonemptyAP A ∧
        ∀ B ∈ F, insert c S ⊆ B → B = A) := by
  classical
  let L := largeNonAPs F c
  let E := exceptionalOwners F c R
  let N := L \ E
  have hEL : E ⊆ L := by
    intro A hA
    exact mem_filter.mpr ⟨(mem_filter.mp hA).1,(mem_filter.mp hA).2.1⟩
  have hf (A : Finset ℕ) (hA : A ∈ N) : A ∈ rootedLarge F c :=
    (mem_filter.mp (mem_sdiff.mp hA).1).1
  have hv : ∀ A : Finset ℕ, ∃ S, A ∈ N →
      DefectCharge A c S ∧ S ∉ R.image reservePair := by
    intro A
    by_cases hA : A ∈ N
    · obtain ⟨hL,hE⟩ := mem_sdiff.mp hA
      have hNA := (mem_filter.mp hL).2
      have hn : ¬ ∀ S, DefectCharge A c S → S ∈ R.image reservePair :=
        fun h => hE (mem_filter.mpr ⟨hf A hA,hNA,h⟩)
      push_neg at hn
      obtain ⟨S,hD,hnot⟩ := hn
      exact ⟨S,fun _ => ⟨hD,hnot⟩⟩
    · exact ⟨∅,fun h => (hA h).elim⟩
  choose charge hcharge using hv
  have own {A B : Finset ℕ} (hA : A ∈ N) (hB : B ∈ F)
      (hsub : insert c (charge A) ⊆ B) : B = A := by
    obtain ⟨⟨_,x,y,z,he,hdef⟩,_⟩ := hcharge A hA
    have hAF := (mem_filter.mp (mem_filter.mp (hf A hA)).1).1
    apply Classical.byContradiction
    intro hne
    rw [he] at hsub
    exact defectiveTriple_private hF.1.1 hAF hB (Ne.symm hne) hdef
      ⟨hsub (by simp),hsub (by simp),hsub (by simp)⟩
  have contained {A : Finset ℕ} (hA : A ∈ N) : insert c (charge A) ⊆ A := by
    obtain ⟨⟨_,x,y,z,he,_,_,hx,hy,hz,_⟩,_⟩ := hcharge A hA
    rw [he]
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  have hchargeCard {A : Finset ℕ} (hA : A ∈ N) : (charge A).card = 2 := by
    obtain ⟨⟨hn,x,y,z,he,ht⟩,_⟩ := hcharge A hA
    have hcard : ({x,y,z} : Finset ℕ).card = 3 := by
      have hxy := ht.1
      have hyz := ht.2.1
      rw [card_insert_of_not_mem (by simp [hxy.ne,(hxy.trans hyz).ne]),card_pair hyz.ne]
    rw [← he,card_insert_of_not_mem hn] at hcard
    omega
  refine ⟨N.image charge,?_,?_,?_,?_,?_⟩
  · intro S hS
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hS
    have hAF := (mem_filter.mp (mem_filter.mp (hf A hA)).1).1
    refine mem_powersetCard.mpr ⟨?_,hchargeCard hA⟩
    intro x hx
    have hxA := contained hA (mem_insert_of_mem hx)
    exact mem_erase.mpr ⟨fun he => (hcharge A hA).1.1 (he ▸ hx),
      mem_Icc.mpr (hF.1.1.1 A hAF _ hxA)⟩
  · rw [card_image_of_injOn]
    · exact card_sdiff_add_card_eq_card hEL
    · intro A hA B hB he
      have hBF := (mem_filter.mp (mem_filter.mp (hf B hB)).1).1
      exact (own hA hBF (by rw [he]; exact contained hB)).symm
  · rw [disjoint_left]
    intro S hS hR
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hS
    exact (hcharge A hA).2 hR

  · intro S hS
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hS
    constructor
    · intro hF'
      have he := own hA hF' Subset.rfl
      have hg := (mem_filter.mp (hf A hA)).2
      rw [← he,card_insert_of_not_mem (hcharge A hA).1.1,hchargeCard hA] at hg
      omega
    · intro hap
      obtain ⟨⟨_,x,y,z,he,ht⟩,_⟩ := hcharge A hA
      rw [he] at hap
      have hh := tripleHull_subset_of_AP hap
        (by simp : x ∈ ({x,y,z} : Finset ℕ)) (by simp : y ∈ ({x,y,z} : Finset ℕ))
        (by simp : z ∈ ({x,y,z} : Finset ℕ))
      exact ht.2.2.2.2.2 (hh.trans (he ▸ contained hA))
  · intro S hS
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hS
    exact ⟨A,hf A hA,(mem_filter.mp (mem_sdiff.mp hA).1).2,
      fun B hB h => own hA hB h⟩

#print axioms exceptional_missing_count
#print axioms ordinary_private_charges
#print axioms exceptional_position

end Erdos272.Nonstarred
