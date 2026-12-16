import Nonstarred.OneSidedAllocationLean.DisjointCorePairs
import Nonstarred.OneSidedAllocationLean.CoreInsideDepth

namespace Erdos272.Nonstarred

open Finset

private theorem pair_count_from_rows {ι : Type*} (S : Finset ι)
    (P : ι → ι → Prop) [DecidableRel P] {b : ℕ}
    (hb : ∀ A ∈ S, (S.filter fun B => P A B).card ≤ b) :
    ((S ×ˢ S).filter fun p => P p.1 p.2).card ≤ S.card*b := by
  have h : ((S ×ˢ S).filter fun p => P p.1 p.2).card = ∑ A ∈ S, (S.filter (P A)).card := by
    simp only [card_filter, sum_product]
  rw [h]
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using sum_le_sum hb

private theorem intersection_later_endpoint_mem {A B : Finset ℕ} {a b d : ℕ}
    (hd : 0 < d) (hAP : APWithStep A d) (hBP : APWithStep B d)
    (ha : a ∈ A) (hb : b ∈ B)
    (haMax : ∀ x ∈ A, x ≤ a) (hab : a ≤ b) (hmeet : (A∩B).Nonempty) : a ∈ B := by
  obtain ⟨z,hz⟩ := hmeet
  obtain ⟨hzA,hzB⟩ := mem_inter.mp hz
  obtain ⟨r,hr⟩ := ap_step_in_one_residue hAP
  have hmod : a ≡ z [MOD d] := (hr _ ha).trans (hr _ hzA).symm
  have hdiv := offset_dvd_iff_modEq.mpr hmod
  exact rooted_ap_covers_right_gcd_pair hd hBP hzB ⟨b,hb,hab⟩ (haMax z hzA) le_rfl
    (Nat.dvd_gcd hdiv hdiv) (by simp)

theorem disjoint_core_lower_from_depth {d b : ℕ} {S : Finset (Finset ℕ)}
    (P : Finset ℕ → Finset ℕ) (right : Finset ℕ → ℕ)
    (hd : 0 < d) (hap : ∀ A ∈ S, APWithStep (P A) d)
    (hr : ∀ A ∈ S, right A ∈ P A ∧ ∀ x ∈ P A, x ≤ right A)
    (hdepth : ∀ x, (insideCoreAt S P x).card ≤ b) :
    S.card*S.card ≤ (orderedDisjointCorePairs S P).card+2*S.card*b := by
  classical
  let C := (S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ Disjoint (P p.1) (P p.2)
  let E := (S ×ˢ S).filter fun p => right p.1 ∈ P p.2
  let J := E.map (Equiv.prodComm _ _).toEmbedding
  have hcover : S ×ˢ S ⊆ C ∪ E ∪ J := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    by_cases he : p.1 = p.2
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,he ▸ (hr _ h₁).1⟩))
    · by_cases hx : Disjoint (P p.1) (P p.2)
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,he,hx⟩))
      · have hmeet : (P p.1 ∩ P p.2).Nonempty := by
          by_contra! h
          exact hx (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h))
        rcases le_total (right p.1) (right p.2) with hle | hle
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,
            intersection_later_endpoint_mem hd (hap _ h₁) (hap _ h₂)
              (hr _ h₁).1 (hr _ h₂).1 (hr _ h₁).2 hle hmeet⟩))
        · have hmeet' : (P p.2 ∩ P p.1).Nonempty := by rw [inter_comm]; exact hmeet
          have hin := intersection_later_endpoint_mem hd (hap _ h₂) (hap _ h₁)
            (hr _ h₂).1 (hr _ h₁).1 (hr _ h₂).2 hle hmeet'
          exact mem_union_right _ (mem_map.mpr
            ⟨(p.2,p.1),mem_filter.mpr ⟨mem_product.mpr ⟨h₂,h₁⟩,hin⟩,rfl⟩)
  have hE : E.card ≤ S.card*b :=
    pair_count_from_rows S (fun A B => right A ∈ P B) (fun A _ => hdepth (right A))
  have hJ : J.card = E.card := card_map _
  have h := (card_le_card hcover).trans (card_union_le _ _)
  rw [card_product,hJ] at h
  have h' := card_union_le C E
  change _ ≤ C.card+2*S.card*b
  rw [Nat.mul_assoc,two_mul]
  omega

theorem disjoint_core_lower_from_residues {b : ℕ} {S : Finset (Finset ℕ)}
    (P : Finset ℕ → Finset ℕ) (r : Finset ℕ → ℕ)
    (hr : ∀ A ∈ S, (S.filter fun B => r A = r B).card ≤ b)
    (hres : ∀ A ∈ S, ∀ B ∈ S, r A ≠ r B → Disjoint (P A) (P B)) :
    S.card*S.card ≤ (orderedDisjointCorePairs S P).card+S.card*b := by
  classical
  let E := (S ×ˢ S).filter fun p => r p.1 = r p.2
  let C := orderedDisjointCorePairs S P
  have hsub : S ×ˢ S ⊆ C ∪ E := by
    intro p hp
    obtain ⟨hA,hB⟩ := mem_product.mp hp
    by_cases he : r p.1 = r p.2
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,he⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,fun h => he (congrArg r h),hres _ hA _ hB he⟩)
  have hb : E.card ≤ S.card*b := pair_count_from_rows S (fun A B => r A = r B) hr
  have h := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_product] at h
  exact h.trans (add_le_add_left hb _)

theorem selected_core_cardinality_from_incidence {n d b : ℕ} {F S : Finset (Finset ℕ)}
    (hF : Admissible n F) (hS : S ⊆ F) (P : Finset ℕ → Finset ℕ)
    (right r : Finset ℕ → ℕ)
    {U K h : ℝ} (hU : 0 ≤ U) (hK : 0 ≤ K) (hh : 0 ≤ h)
    (hP : ∀ A ∈ S, P A ⊆ A) (hin : ∀ A ∈ S, ((P A).card : ℝ) ≤ K)
    (hout : ∀ A ∈ S, ((A \ P A).card : ℝ) ≤ h)
    (hmult : ∀ z ∈ Icc 1 n, ((outsideCoreAt S P z).card : ℝ) ≤ U)
    (hd : 0 < d) (hap : ∀ A ∈ S, APWithStep (P A) d)
    (hr : ∀ A ∈ S, right A ∈ P A ∧ ∀ x ∈ P A, x ≤ right A)
    (hdepth : ∀ x, (insideCoreAt S P x).card ≤ 2*n)
    (hresb : ∀ A ∈ S, (S.filter fun B => r A = r B).card ≤ b)
    (hres : ∀ A ∈ S, ∀ B ∈ S, r A ≠ r B → Disjoint (P A) (P B)) :
    (S.card : ℝ) ≤ min (4*(n : ℝ)) b+U*(2*K+h) := by
  by_cases hS' : S.Nonempty
  · have hm : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hS'
    have hup := disjoint_core_pair_bound_from_outside_multiplicity hF hS P hU hP hin hout hmult
    have hr₁ := disjoint_core_lower_from_depth P right hd hap hr hdepth
    have hr₂ := disjoint_core_lower_from_residues P r hresb hres
    have hl₁ : (S.card : ℝ)*(S.card : ℝ) ≤
        (orderedDisjointCorePairs S P).card+2*(S.card : ℝ)*(2*(n : ℝ)) := by exact_mod_cast hr₁
    have hl₂ : (S.card : ℝ)*(S.card : ℝ) ≤
        (orderedDisjointCorePairs S P).card+(S.card : ℝ)*b := by exact_mod_cast hr₂
    rw [← min_add_add_right]
    apply le_min
    · apply le_of_mul_le_mul_left _ hm
      nlinarith only [hup,hl₁]
    · apply le_of_mul_le_mul_left _ hm
      nlinarith only [hup,hl₂]
  · have he := not_nonempty_iff_eq_empty.mp hS'
    rw [he,card_empty,Nat.cast_zero]
    exact add_nonneg (le_min (by positivity) (by positivity))
      (mul_nonneg hU (add_nonneg (mul_nonneg (by norm_num) hK) hh))

#print axioms disjoint_core_lower_from_depth
#print axioms disjoint_core_lower_from_residues
#print axioms selected_core_cardinality_from_incidence

end Erdos272.Nonstarred
