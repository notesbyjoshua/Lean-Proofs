import Nonstarred.Cutoff820.AllOrders.Compensate

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

variable {n c x y : ℕ} {A W P : Finset ℕ} {F Q : Finset (Finset ℕ)}

def EvenPair (c : ℕ) (e : Finset ℕ) : Prop := ∀ x ∈ e, 2 ∣ gapSize c x

theorem even_missing (hF : Admissible n F) (hw : W ∈ F)
    (ho : ∀ t ∈ W, ¬ 2 ∣ gapSize c t) :
    ((noncentralGround n c).powersetCard 2).filter (EvenPair c) ⊆
      missing (noncentralGround n c) (edges F (noncentralGround n c) c) := by
  intro e he
  obtain ⟨he,hp⟩ := mem_filter.mp he
  refine mem_sdiff.mpr ⟨he,fun hh => ?_⟩
  obtain ⟨t,ht⟩ := admissible_members_meet hF hw
    (show insert c e ∈ F from (mem_filter.mp hh).2)
  obtain ⟨ht,ht'⟩ := mem_inter.mp ht
  apply ho t ht
  rcases mem_insert.mp ht' with rfl|h
  · simp [gapSize]
  · exact hp _ h

theorem nearest_odd_component (_hx : x ∈ A) (ho : ¬ 2 ∣ gapSize c x)
    (hm : ∀ t ∈ A, ¬ 2 ∣ gapSize c t → gapSize c x ≤ gapSize c t)
    (hp : P ⊆ A) (hap : NonemptyAP P) (hc : c ∈ P) (hx' : x ∈ P) :
    P ⊆ component A c (gapSize c x) := by
  have hn : x ≠ c := by intro h; subst x; simp [gapSize] at ho
  obtain ⟨d,hd,hl⟩ := line_of_ap hap
  have hdiv := gap_mod.mp (hl c hc x hx').residue
  obtain ⟨t,ht,he,_⟩ := first_step hl hd hc hx' hn
  have h₁ := hm t (hp ht) (by rw [he]; exact fun h => ho (h.trans hdiv))
  have h₂ := Nat.le_of_dvd (gap_pos hn) hdiv
  rw [show gapSize c x = d by omega]
  exact component_contains hp hl hc (dvd_refl _) (fun _ hz => (hl c hc _ hz).residue)

/-- A nearest odd site has an incident deficiency, even if closer even sites exist. -/
theorem odd_incident (hc : c ∈ A) (ha : ¬ NonemptyAP A)
    (hx : x ∈ A) (ho : ¬ 2 ∣ gapSize c x)
    (hm : ∀ t ∈ A, ¬ 2 ∣ gapSize c t → gapSize c x ≤ gapSize c t) :
    ∃ y, ({x,y} : Finset ℕ) ∈ deficiencies A c := by
  have hn : x ≠ c := by intro h; subst x; simp [gapSize] at ho
  let d := gapSize c x
  have hne : (A \ component A c d).Nonempty := by
    by_contra he
    have hsub : A ⊆ component A c d := fun t ht => by
      by_contra h'
      exact he ⟨t,mem_sdiff.mpr ⟨ht,h'⟩⟩
    have heq := Subset.antisymm hsub (filter_subset _ _)
    have hl := component_line A c d
    rw [← heq] at hl
    exact ha (full_track_ap (gap_pos hn) le_rfl hc (hl c hc))
  obtain ⟨z,hz⟩ := hne
  have hcomp : x ∈ component A c d := by
    have hsub : ({c,x} : Finset ℕ) ⊆ A := insert_subset hc (singleton_subset_iff.mpr hx)
    exact nearest_odd_component hx ho hm hsub
      (nonemptyAP_of_card_le_two ⟨c,by simp⟩ card_le_two) (by simp) (by simp) (by simp)
  obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
  have hz₁ : z ≠ c := fun e => hz' (e.symm ▸ component_root hc _)
  have hz₂ : z ≠ x := fun e => hz' (e.symm ▸ hcomp)
  have he : ({x,z} : Finset ℕ) ⊆ A.erase c :=
    insert_subset (mem_erase.mpr ⟨hn,hx⟩) (singleton_subset_iff.mpr (mem_erase.mpr ⟨hz₁,hz⟩))
  refine ⟨z,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨he,card_pair hz₂.symm⟩,
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hc (he.trans (erase_subset _ _)),?_⟩,?_⟩⟩⟩
  · rw [card_insert_of_not_mem (by simp [hn.symm,hz₁.symm]),card_pair hz₂.symm]
  · intro P hp hap hs
    exact hz' (nearest_odd_component hx ho hm hp hap (hs (by simp)) (hs (by simp)) (hs (by simp)))

#print axioms odd_incident

theorem last_adjacent (hx : x ∈ A) (hy : y ∈ A) (hxy : x < y) :
    ∃ t, NextSite A t y := by
  let T := A.filter fun u => u < y
  have hn : T.Nonempty := ⟨x,mem_filter.mpr ⟨hx,hxy⟩⟩
  obtain ⟨ht,hl⟩ := mem_filter.mp (max'_mem T hn)
  refine ⟨_,ht,hy,hl,?_⟩
  intro z hz hh
  exact le_of_not_gt fun he => (not_le_of_gt hh) (le_max' T _ (mem_filter.mpr ⟨hz,he⟩))

/-- A present enclosure pays with an adjacent edge at the specified endpoint. -/
theorem endpoint_compensation (hF : Admissible n F) (ha : A ∈ F) (hc : c ∈ A)
    (hxy : x < y) (hcx : c < x) (he : ({x,y} : Finset ℕ) ∈ deficiencies A c)
    (hi : Icc x y ∈ F) {u : ℕ} (hu : u ∈ ({x,y} : Finset ℕ))
    (hq : Q ⊆ enclosures F (noncentralGround n c) c) :
    ∃ e ∈ deficiencies A c \ Q, u ∈ e := by
  have hn : A ≠ Icc x y := by
    intro eq
    rw [eq] at hc
    exact (not_le_of_gt hcx) (mem_Icc.mp hc).1
  have ht := hF.1.1.2 A ha _ hi hn
  have sub := (mem_powersetCard.mp (mem_filter.mp he).1).1
  have hx : x ∈ A := (mem_erase.mp (sub (by simp))).2
  have hy : y ∈ A := (mem_erase.mp (sub (by simp))).2
  have left : x ∈ A ∩ Icc x y := mem_inter.mpr ⟨hx,mem_Icc.mpr (by omega)⟩
  have right : y ∈ A ∩ Icc x y := mem_inter.mpr ⟨hy,mem_Icc.mpr (by omega)⟩
  simp only [mem_insert,mem_singleton] at hu
  rcases hu with hux|huy
  · obtain ⟨t,h⟩ := next_exists hx hy hxy
    have := h.gap y hy hxy
    have := h.lt
    exact ⟨{x,t},mem_sdiff.mpr ⟨trace_deficiency h ht left right (mem_Icc.mpr (by omega))
      (mem_Icc.mpr (by omega)) he,fun h' => next_not_enclosed hF ha h (hq h')⟩,by simp [hux]⟩
  · obtain ⟨t,h⟩ := last_adjacent hx hy hxy
    have := h.lt
    have hxt : x ≤ t := le_of_not_gt (fun h' => (not_le_of_gt hxy) (h.gap x hx h'))
    exact ⟨{t,y},mem_sdiff.mpr ⟨trace_deficiency h ht left right (mem_Icc.mpr (by omega))
      (mem_Icc.mpr (by omega)) he,fun h' => next_not_enclosed hF ha h (hq h')⟩,by simp [huy]⟩

theorem odd_payment (hF : Admissible n F) (hw : W ∈ F)
    (ho : ∀ t ∈ W, ¬ 2 ∣ gapSize c t) (ha : A ∈ crookedMembers F) (hc : c ∈ A)
    (hq : Q ⊆ enclosures F (noncentralGround n c) c) (hpos : ∀ e ∈ Q, ∀ x ∈ e, c < x) :
    (deficiencies A c ∩ absentEnclosures F Q).Nonempty ∨
      ∃ e ∈ deficiencies A c \ Q, ¬ EvenPair c e := by
  obtain ⟨ha,hcrook⟩ := mem_filter.mp ha
  obtain ⟨t,ht⟩ := admissible_members_meet hF ha hw
  let T := A.filter fun x => ¬ 2 ∣ gapSize c x
  have hn : T.Nonempty :=
    ⟨t,mem_filter.mpr ⟨(mem_inter.mp ht).1,ho _ (mem_inter.mp ht).2⟩⟩
  obtain ⟨x,hx,hm⟩ := exists_min_image T (gapSize c) hn
  obtain ⟨hx,hodd⟩ := mem_filter.mp hx
  obtain ⟨y,he⟩ := odd_incident hc hcrook hx hodd
    (fun u hu hu' => hm u (mem_filter.mpr ⟨hu,hu'⟩))
  let e : Finset ℕ := {x,y}
  have hx' : x ∈ e := by simp [e]
  by_cases h : e ∈ Q
  · by_cases hab : e ∈ absentEnclosures F Q
    · exact Or.inl ⟨e,mem_inter.mpr ⟨he,hab⟩⟩
    have hi : ∃ s t : ℕ, s < t ∧ e = {s,t} ∧ Icc s t ∈ F :=
      not_not.mp fun hn' => hab (mem_filter.mpr ⟨h,hn'⟩)
    obtain ⟨s,t,hst,eq,hi⟩ := hi
    have hs := hpos e h s (by rw [eq]; simp)
    change e ∈ deficiencies A c at he
    rw [eq] at he hx'
    obtain ⟨f,hf,hx''⟩ := endpoint_compensation hF ha hc hst hs he hi hx' hq
    exact Or.inr ⟨f,hf,fun hh => hodd (hh _ hx'')⟩
  · exact Or.inr ⟨e,mem_sdiff.mpr ⟨he,h⟩,fun hh => hodd (hh _ hx')⟩

#print axioms odd_payment
#print axioms even_missing
end Erdos272.Nonstarred.Cutoff820.AllOrders
