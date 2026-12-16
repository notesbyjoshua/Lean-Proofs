import Nonstarred.OneSidedAllocationLean.LongestCore
import Nonstarred.RefinedCountingLean.WeightedMarks
import Mathlib.Data.Finset.Sort

namespace Erdos272.Nonstarred

open Finset

noncomputable def orderedPoint (A : Finset ℕ) (i : ℕ) : ℕ :=
  if hi : i < A.card then A.orderEmbOfFin rfl ⟨i,hi⟩ else 0

theorem ordered_point_mem {A : Finset ℕ} {i : ℕ} (hi : i < A.card) :
    orderedPoint A i ∈ A := by
  simpa only [orderedPoint,dif_pos hi] using A.orderEmbOfFin_mem rfl ⟨i,hi⟩

theorem ordered_point_strict {A : Finset ℕ} {i j : ℕ} (hij : i < j) (hj : j < A.card) :
    orderedPoint A i < orderedPoint A j := by
  simp only [orderedPoint,dif_pos (hij.trans hj),dif_pos hj]
  exact (A.orderEmbOfFin rfl).strictMono hij

theorem ordered_points_consecutive {A : Finset ℕ} {i x : ℕ}
    (hi : i+1 < A.card) (hx : x ∈ A) :
    ¬ (orderedPoint A i < x ∧ x < orderedPoint A (i+1)) := by
  intro h
  have hex : ∃ j : Fin A.card, A.orderEmbOfFin rfl j = x := by
    have he := A.range_orderEmbOfFin rfl
    change x ∈ Set.range (A.orderEmbOfFin rfl)
    rw [he]
    exact hx
  obtain ⟨j,rfl⟩ := hex
  have hi' : i < A.card := by omega
  simp only [orderedPoint,dif_pos hi',dif_pos hi] at h
  have h₁ : i < j.val := (A.orderEmbOfFin rfl).lt_iff_lt.mp h.1
  have h₂ : j.val < i+1 := (A.orderEmbOfFin rfl).lt_iff_lt.mp h.2
  omega

noncomputable def orderedGapWidth (A : Finset ℕ) (i : ℕ) : ℕ :=
  orderedPoint A (i+1)-orderedPoint A i

theorem ordered_gap_span {A : Finset ℕ} {n : ℕ} (hA : A ⊆ Icc 1 n) (hN : 0 < A.card) :
    (∑ i ∈ range (A.card-1), (orderedGapWidth A i : ℝ)) ≤ (n : ℝ)-1 := by
  have h : (∑ i ∈ range (A.card-1), (orderedGapWidth A i : ℝ)) =
      (orderedPoint A (A.card-1) : ℝ)-(orderedPoint A 0 : ℝ) := by
    rw [← sum_range_sub (fun i => (orderedPoint A i : ℝ)) (A.card-1)]
    apply sum_congr rfl
    intro i hi
    have hlt : i+1 < A.card := by have := mem_range.mp hi; omega
    exact Nat.cast_sub (ordered_point_strict (by omega) hlt).le
  rw [h]
  have h₁ := (mem_Icc.mp (hA (ordered_point_mem hN))).1
  have h₂ := (mem_Icc.mp (hA (ordered_point_mem (show A.card-1 < A.card by omega)))).2
  have h₁' : (1 : ℝ) ≤ orderedPoint A 0 := by exact_mod_cast h₁
  have h₂' : (orderedPoint A (A.card-1) : ℝ) ≤ n := by exact_mod_cast h₂
  linarith only [h₁',h₂']

private noncomputable def ownerGapMarks (A : Finset ℕ) (i : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (markedGapWitnesses A (orderedPoint A i) (orderedPoint A (i+1))).map
    ⟨fun z => (orderedGapWidth A i,orderedPoint A i,z),by intro a b h; exact congrArg (fun p => p.2.2) h⟩

noncomputable def ownerMarks (A : Finset ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (range (A.card-1)).biUnion (ownerGapMarks A)

theorem deep_owner_mark_catalogue {n t h : ℕ} {F S : Finset (Finset ℕ)}
    (hF : Admissible n F) (hS : S ⊆ F) (ht : 0 < t)
    (hsize : ∀ A ∈ S, t < A.card)
    (hdeep : ∀ A ∈ S, ∀ P, LongestAPCore A P → h ≤ (A \ P).card)
    {D : ℝ} (hD : 0 < D) (hscale : ((n : ℝ)-1)/D ≤ t/2)
    (hsupply : (∑ d ∈ Icc 1 n, max 0 (1-(d : ℝ)/D)) ≤ D/2) :
    (S.card : ℝ)*((h : ℝ)*((t : ℝ)/2)) ≤ (n : ℝ)^2*(D/2) := by
  classical
  let W := fun d : ℕ => max 0 (1-(d : ℝ)/D)
  let U := Icc 1 n ×ˢ (Icc 1 n ×ˢ Icc 1 n)
  have hslot {A : Finset ℕ} (hA : A ∈ S) {i : ℕ} (hi : i ∈ range (A.card-1)) :
      i+1 < A.card ∧ orderedPoint A i ∈ A ∧ orderedPoint A (i+1) ∈ A ∧
      orderedPoint A i < orderedPoint A (i+1) := by
    have hh := hsize A hA
    have hi' : i+1 < A.card := by have := mem_range.mp hi; omega
    exact ⟨hi',ordered_point_mem (by omega),ordered_point_mem hi',
      ordered_point_strict (by omega) hi'⟩
  have hspec {A : Finset ℕ} {p : ℕ × ℕ × ℕ} (hp : p ∈ ownerMarks A) :
      ∃ v, v = p.2.1+p.1 ∧ p.2.1 ∈ A ∧ v ∈ A ∧
        (DefectiveTriple A p.2.2 p.2.1 v ∨ DefectiveTriple A p.2.1 v p.2.2) := by
    obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hp
    obtain ⟨_,hzdef⟩ := mem_filter.mp hz
    have hh : i+1 < A.card := by have := mem_range.mp hi; omega
    have hlt := ordered_point_strict (show i < i+1 by omega) hh
    refine ⟨orderedPoint A (i+1),?_,ordered_point_mem (by omega),ordered_point_mem hh,hzdef⟩
    change orderedPoint A (i+1) = orderedPoint A i+orderedGapWidth A i
    unfold orderedGapWidth
    omega
  have hU (A : Finset ℕ) (hA : A ∈ S) : ownerMarks A ⊆ U := by
    intro p hp
    obtain ⟨v,hv,hu,hvA,hdef⟩ := hspec hp
    have hG {x : ℕ} (hx : x ∈ A) : x ∈ Icc 1 n := mem_Icc.mpr (hF.1.1.1 A (hS hA) x hx)
    have hv' := mem_Icc.mp (hG hvA)
    have hx : p.2.2 ∈ A := hdef.elim (fun h => h.2.2.1) (fun h => h.2.2.2.2.1)
    have hd : p.2.1 < v := hdef.elim (fun h => h.2.1) (fun h => h.1)
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,mem_product.mpr ⟨hG hu,hG hx⟩⟩
  have hpriv A (hA : A ∈ S) B (hB : B ∈ S) (hne : A ≠ B) :
      Disjoint (ownerMarks A) (ownerMarks B) := by
    rw [disjoint_left]
    intro p hp hq
    obtain ⟨v,hv,hu,hvA,hd⟩ := hspec hp
    obtain ⟨w,hw,huB,hwB,hd'⟩ := hspec hq
    have hBz : p.2.2 ∈ B := hd'.elim (fun h => h.2.2.1) (fun h => h.2.2.2.2.1)
    have hvB : v ∈ B := ((hv.trans hw.symm).symm ▸ hwB)
    rcases hd with h | h
    · exact defectiveTriple_private hF.1.1 (hS hA) (hS hB) hne h ⟨hBz,huB,hvB⟩
    · exact defectiveTriple_private hF.1.1 (hS hA) (hS hB) hne h ⟨huB,hvB,hBz⟩
  have howner A (hA : A ∈ S) :
      (h : ℝ)*((t : ℝ)/2) ≤ ∑ p ∈ ownerMarks A, W p.1 := by
    let G := range (A.card-1)
    have hdis i (hi : i ∈ G) j (hj : j ∈ G) (hne : i ≠ j) :
        Disjoint (ownerGapMarks A i) (ownerGapMarks A j) := by
      rw [disjoint_left]
      intro p hpi hpj
      obtain ⟨z,_,rfl⟩ := mem_map.mp hpi
      obtain ⟨y,_,he⟩ := mem_map.mp hpj
      have hpoint : orderedPoint A j = orderedPoint A i := congrArg (fun q : ℕ × ℕ × ℕ => q.2.1) he
      rcases lt_or_gt_of_ne hne with hij | hji
      · exact (ordered_point_strict hij (by have := (hslot hA hj).1; omega)).ne hpoint.symm
      · exact (ordered_point_strict hji (by have := (hslot hA hi).1; omega)).ne hpoint
    have he : (∑ p ∈ ownerMarks A, W p.1) =
        ∑ i ∈ G, ((markedGapWitnesses A (orderedPoint A i) (orderedPoint A (i+1))).card : ℝ)*
          W (orderedGapWidth A i) := by
      unfold ownerMarks
      rw [sum_biUnion hdis]
      apply sum_congr rfl
      intro i hi
      simp [ownerGapMarks,nsmul_eq_mul]
    rw [he]
    have hh : (∑ i ∈ G, (h : ℝ)*W (orderedGapWidth A i)) ≤
        ∑ i ∈ G, ((markedGapWitnesses A (orderedPoint A i) (orderedPoint A (i+1))).card : ℝ)*
          W (orderedGapWidth A i) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hlt,hu,hv,huv⟩ := hslot hA hi
      have hgap : ∀ x ∈ A, orderedPoint A i < x → x < orderedPoint A (i+1) → False := by
        intro x hx hlo hhi
        exact ordered_points_consecutive hlt hx ⟨hlo,hhi⟩
      have hmark := deep_gap_witnesses_from_longest_core hu hv huv hgap (hdeep A hA)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmark) (le_max_left _ _)
    rw [← mul_sum] at hh
    have hcount : (t : ℝ) ≤ G.card := by
      have hs := hsize A hA
      exact_mod_cast (show t ≤ G.card by simp [G]; omega)
    have hspan := ordered_gap_span (fun x hx => mem_Icc.mpr (hF.1.1.1 A (hS hA) x hx))
      (show 0 < A.card by have := hsize A hA; omega)
    have hw := marked_gap_weight_lower G (orderedGapWidth A) hD hcount hspan hscale
    exact (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg h)).trans hh
  apply marked_members_weight_upper S U ownerMarks (fun p => W p.1) hU hpriv
    (fun _ _ => le_max_left _ _) howner
  have hu : (∑ p ∈ U, W p.1) = (n : ℝ)^2*(∑ d ∈ Icc 1 n, W d) := by
    simp only [U,sum_product,sum_const,nsmul_eq_mul,card_product,Nat.card_Icc,
      Nat.add_sub_cancel, Nat.cast_mul,← mul_sum]
    ring
  rw [hu]
  exact mul_le_mul_of_nonneg_left hsupply (sq_nonneg (n : ℝ))

#print axioms ordered_gap_span
#print axioms deep_owner_mark_catalogue

end Erdos272.Nonstarred
