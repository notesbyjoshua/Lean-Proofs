import Nonstarred.OneSidedAllocationLean.UsableCoreGaps

namespace Erdos272.Nonstarred

open Finset

def LongestAPCore (A P : Finset ℕ) : Prop :=
  P ⊆ A ∧ NonemptyAP P ∧ ∀ T ⊆ A, NonemptyAP T → T.card ≤ P.card

theorem exists_longest_ap_core {A : Finset ℕ} (hA : A.Nonempty) :
    ∃ P, LongestAPCore A P := by
  classical
  let K := A.powerset.filter NonemptyAP
  obtain ⟨a,ha⟩ := hA
  have hs : NonemptyAP ({a} : Finset ℕ) := by
    refine ⟨a,1,1,by decide,by decide,?_⟩
    intro x
    simp only [mem_singleton,mul_one,Nat.lt_one_iff]
    simp
  have hK : K.Nonempty := ⟨{a},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr ha),hs⟩⟩
  obtain ⟨P,hP,hmax⟩ := exists_max_image K Finset.card hK
  exact ⟨P,mem_powerset.mp (mem_filter.mp hP).1,(mem_filter.mp hP).2,
    fun T ht hAP => hmax T (mem_filter.mpr ⟨mem_powerset.mpr ht,hAP⟩)⟩

theorem longest_core_gap_private_witness {A P : Finset ℕ} {u v z : ℕ}
    (hP : LongestAPCore A P) (hu : u ∈ P) (hv : v ∈ P) (huv : u < v)
    (hgap : ∀ x ∈ A, u < x → x < v → False)
    (hzA : z ∈ A) (hzP : z ∉ P) :
    DefectiveTriple A z u v ∨ DefectiveTriple A u v z := by
  classical
  have hsub : P ⊆ gapCore A u v := by
    intro x hx
    apply mem_filter.mpr
    refine ⟨hP.1 hx,?_⟩
    rcases lt_trichotomy x u with hl | he | hr
    · exact Or.inr (Or.inr (Or.inl ⟨hl,(tripleHull_subset_of_AP hP.2.1 hx hu hv).trans hP.1⟩))
    · exact Or.inl he
    · rcases lt_trichotomy x v with h | he | h
      · exact (hgap x (hP.1 hx) hr h).elim
      · exact Or.inr (Or.inl he)
      · exact Or.inr (Or.inr (Or.inr ⟨h,(tripleHull_subset_of_AP hP.2.1 hu hv hx).trans hP.1⟩))
  have hn : z ∉ gapCore A u v := by
    intro hz
    have hss : P ⊂ gapCore A u v := Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub,fun he => hzP (he.symm ▸ hz)⟩
    obtain ⟨a,k,hk,hr⟩ := gapCore_is_progression (hP.1 hu) (hP.1 hv) huv hgap
    have h := hP.2.2 _ (filter_subset _ _) ⟨a,v-u,k,by omega,hk,hr⟩
    exact (not_lt_of_ge h) (card_lt_card hss)
  exact outside_gapCore_defective hzA (hP.1 hu) (hP.1 hv) huv hgap hn

theorem deep_gap_witnesses_from_longest_core {A : Finset ℕ} {u v h : ℕ}
    (hu : u ∈ A) (hv : v ∈ A) (huv : u < v)
    (hgap : ∀ x ∈ A, u < x → x < v → False)
    (hdeep : ∀ P, LongestAPCore A P → h ≤ (A \ P).card) :
    h ≤ (markedGapWitnesses A u v).card := by
  obtain ⟨P,hP⟩ := exists_longest_ap_core (⟨u,hu⟩ : A.Nonempty)
  apply marked_gap_witness_count hu hv huv hgap
  intro Q hQA hAP
  have hc := hP.2.2 Q hQA hAP
  have hq := card_sdiff_add_card_eq_card hQA
  have hp := card_sdiff_add_card_eq_card hP.1
  have hh := hdeep P hP
  omega

#print axioms exists_longest_ap_core
#print axioms longest_core_gap_private_witness
#print axioms deep_gap_witnesses_from_longest_core

end Erdos272.Nonstarred
