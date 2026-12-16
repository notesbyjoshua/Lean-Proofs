import Nonstarred.InducedPaths.Gap
import Mathlib.Data.Finset.Max

namespace Erdos272.Nonstarred

open Finset

noncomputable def gapCore (A : Finset ℕ) (u v : ℕ) : Finset ℕ := by
  classical
  exact A.filter fun x => x = u ∨ x = v ∨
    (x < u ∧ tripleHull x u v ⊆ A) ∨ (v < x ∧ tripleHull u v x ⊆ A)

theorem gapCore_is_progression {A : Finset ℕ} {u v : ℕ}
    (hu : u ∈ A) (hv : v ∈ A) (huv : u < v)
    (hgap : ∀ x ∈ A, u < x → x < v → False) :
    ∃ a k : ℕ, 0 < k ∧
      ∀ x, x ∈ gapCore A u v ↔ ∃ i < k, x = a+i*(v-u) := by
  classical
  let R := gapCore A u v
  let d := v-u
  have hd : 0 < d := by dsimp [d]; omega
  have huR : u ∈ R := mem_filter.mpr ⟨hu,Or.inl rfl⟩
  have hvR : v ∈ R := mem_filter.mpr ⟨hv,Or.inr (Or.inl rfl)⟩
  have hR : R.Nonempty := ⟨u,huR⟩
  let a := R.min' hR
  let b := R.max' hR
  have ha : a ∈ R := min'_mem _ _
  have hb : b ∈ R := max'_mem _ _
  have hau : a ≤ u := min'_le _ _ huR
  have hvb : v ≤ b := le_max' _ _ hvR
  have hleft {x : ℕ} (hx : x ∈ R) (hxu : x < u) : tripleHull x u v ⊆ A := by
    rcases (mem_filter.mp hx).2 with he | he | ⟨_,h⟩ | ⟨h,_⟩
    · omega
    · omega
    · exact h
    · omega
  have hright {x : ℕ} (hx : x ∈ R) (hvx : v < x) : tripleHull u v x ⊆ A := by
    rcases (mem_filter.mp hx).2 with he | he | ⟨h,_⟩ | ⟨_,h⟩
    · omega
    · omega
    · omega
    · exact h
  have hdl {x : ℕ} (hx : x ∈ R) (hxu : x ≤ u) : d ∣ u-x := by
    rcases lt_or_eq_of_le hxu with h | rfl
    · change v-u ∣ u-x
      rw [← left_gap_hull_step huv h hgap (hleft hx h)]
      exact Nat.gcd_dvd_left _ _
    · simp
  have hdr {x : ℕ} (hx : x ∈ R) (hux : u ≤ x) : d ∣ x-u := by
    rcases lt_trichotomy x v with h | rfl | h
    · by_cases he : x = u
      · simp [he]
      · exact (hgap x (mem_filter.mp hx).1 (lt_of_le_of_ne hux (Ne.symm he)) h).elim
    · exact dvd_rfl
    · change v-u ∣ x-u
      rw [← right_gap_hull_step huv h hgap (hright hx h)]
      exact Nat.gcd_dvd_right _ _
  have hda := hdl ha hau
  have hsegment {x : ℕ} (hax : a ≤ x) (hxb : x ≤ b) (hx : d ∣ x-a) : x ∈ A := by
    by_cases hxu : x ≤ u
    · rcases lt_or_eq_of_le hau with h | h
      · apply hleft ha h
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hax,by omega⟩,?_⟩
        rw [left_gap_hull_step huv h hgap (hleft ha h)]
        exact hx
      · have he : x = u := by omega
        simpa [he] using hu
    · have he : (x-a)-(u-a) = x-u := by omega
      have hdx : d ∣ x-u := he ▸ Nat.dvd_sub hx hda
      by_cases hxv : x ≤ v
      · have h := Nat.le_of_dvd (by omega) hdx
        have he : x = v := by dsimp [d] at h; omega
        simpa [he] using hv
      · have h : v < b := by omega
        apply hright hb h
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hxb⟩,?_⟩
        rw [right_gap_hull_step huv h hgap (hright hb h)]
        exact hdx
  have hset (x : ℕ) : x ∈ R ↔ a ≤ x ∧ x ≤ b ∧ d ∣ x-a := by
    constructor
    · intro hx
      have hax := min'_le R x hx
      refine ⟨hax,le_max' R x hx,?_⟩
      by_cases hux : u ≤ x
      · have he : (u-a)+(x-u) = x-a := by omega
        exact he ▸ Nat.dvd_add hda (hdr hx hux)
      · have he : (u-a)-(u-x) = x-a := by omega
        exact he ▸ Nat.dvd_sub hda (hdl hx (by omega))
    · rintro ⟨hax,hxb,hdx⟩
      refine mem_filter.mpr ⟨hsegment hax hxb hdx,?_⟩
      by_cases hx₁ : x = u
      · exact Or.inl hx₁
      by_cases hx₂ : x = v
      · exact Or.inr (Or.inl hx₂)
      have hside : x < u ∨ v < x := by
        by_contra! h
        obtain ⟨hxu,hvx⟩ := h
        exact hgap x (hsegment hax hxb hdx) (by omega) (by omega)
      rcases hside with h | h
      · refine Or.inr (Or.inr (Or.inl ⟨h,?_⟩))
        have he : (u-a)-(x-a) = u-x := by omega
        have hux : d ∣ u-x := he ▸ Nat.dvd_sub hda hdx
        have hvx : d ∣ v-x := by
          have he : (u-x)+d = v-x := by dsimp [d]; omega
          exact he ▸ Nat.dvd_add hux (dvd_refl _)
        intro y hy
        obtain ⟨hi,hdiv⟩ := mem_filter.mp hy
        obtain ⟨hxy,hyv⟩ := mem_Icc.mp hi
        have hdy := (Nat.dvd_gcd hux hvx).trans hdiv
        have he : (x-a)+(y-x) = y-a := by omega
        exact hsegment (by omega) (by omega) (he ▸ Nat.dvd_add hdx hdy)
      · refine Or.inr (Or.inr (Or.inr ⟨h,?_⟩))
        have he : (x-a)-(u-a) = x-u := by omega
        have hux : d ∣ x-u := he ▸ Nat.dvd_sub hdx hda
        intro y hy
        obtain ⟨hi,hdiv⟩ := mem_filter.mp hy
        obtain ⟨huy,hyx⟩ := mem_Icc.mp hi
        have hdy := (Nat.dvd_gcd (dvd_refl d) hux).trans hdiv
        have he : (u-a)+(y-u) = y-a := by omega
        exact hsegment (by omega) (by omega) (he ▸ Nat.dvd_add hda hdy)
  obtain ⟨m,hm⟩ := ((hset b).mp hb).2.2
  have hb' : b = a+m*d := by rw [Nat.mul_comm m d]; omega
  refine ⟨a,m+1,by omega,fun x => ?_⟩
  change x ∈ R ↔ _
  rw [hset]
  constructor
  · rintro ⟨hax,hxb,i,hi⟩
    have hx : x = a+i*d := by rw [Nat.mul_comm i d]; omega
    have him : i*d ≤ m*d := by omega
    exact ⟨i,by have := Nat.le_of_mul_le_mul_right him hd; omega,hx⟩
  · change (∃ i < m+1, x = a+i*d) → _
    rintro ⟨i,hi,rfl⟩
    have him := Nat.mul_le_mul_right d (show i ≤ m by omega)
    exact ⟨by omega,by omega,by simp [Nat.mul_comm]⟩

theorem outside_gapCore_defective {A : Finset ℕ} {u v x : ℕ}
    (hx : x ∈ A) (hu : u ∈ A) (hv : v ∈ A) (huv : u < v)
    (hgap : ∀ x ∈ A, u < x → x < v → False) (hout : x ∉ gapCore A u v) :
    DefectiveTriple A x u v ∨ DefectiveTriple A u v x := by
  classical
  have hx₀ : x ≠ u := fun h => hout (mem_filter.mpr ⟨hx,Or.inl h⟩)
  have hx₁ : x ≠ v := fun h => hout (mem_filter.mpr ⟨hx,Or.inr (Or.inl h)⟩)
  have hside : x < u ∨ v < x := by
    by_contra! h
    exact hgap x hx (by omega) (by omega)
  rcases hside with h | h
  · exact Or.inl ⟨h,huv,hx,hu,hv,fun he => hout
      (mem_filter.mpr ⟨hx,Or.inr (Or.inr (Or.inl ⟨h,he⟩))⟩)⟩
  · exact Or.inr ⟨huv,h,hu,hv,hx,fun he => hout
      (mem_filter.mpr ⟨hx,Or.inr (Or.inr (Or.inr ⟨h,he⟩))⟩)⟩

noncomputable def markedGapWitnesses (A : Finset ℕ) (u v : ℕ) : Finset ℕ := by
  classical
  exact A.filter fun x => DefectiveTriple A x u v ∨ DefectiveTriple A u v x

theorem marked_gap_witness_count {A : Finset ℕ} {u v h : ℕ}
    (hu : u ∈ A) (hv : v ∈ A) (huv : u < v)
    (hgap : ∀ x ∈ A, u < x → x < v → False)
    (hcore : ∀ R ⊆ A, NonemptyAP R → h ≤ (A \ R).card) :
    h ≤ (markedGapWitnesses A u v).card := by
  classical
  let R := gapCore A u v
  have hR : R ⊆ A := filter_subset _ _
  obtain ⟨a,k,hk,hrep⟩ := gapCore_is_progression hu hv huv hgap
  have hap : NonemptyAP R := ⟨a,v-u,k,by omega,hk,hrep⟩
  refine (hcore R hR hap).trans (card_le_card ?_)
  intro x hx
  obtain ⟨hxA,hxR⟩ := mem_sdiff.mp hx
  exact mem_filter.mpr ⟨hxA,outside_gapCore_defective hxA hu hv huv hgap hxR⟩

theorem private_marked_gap_witnesses {n : ℕ} {F : Finset (Finset ℕ)} {A B : Finset ℕ}
    {u v : ℕ} (hF : SetValid n F) (hAF : A ∈ F) (hBF : B ∈ F) (hne : A ≠ B)
    (hu : u ∈ B) (hv : v ∈ B) :
    Disjoint (markedGapWitnesses A u v) B := by
  classical
  rw [disjoint_left]
  intro x hx hxB
  rcases (mem_filter.mp hx).2 with h | h
  · exact defectiveTriple_private hF hAF hBF hne h ⟨hxB,hu,hv⟩
  · exact defectiveTriple_private hF hAF hBF hne h ⟨hu,hv,hxB⟩

#print axioms marked_gap_witness_count
#print axioms private_marked_gap_witnesses
#print axioms gapCore_is_progression
#print axioms outside_gapCore_defective

end Erdos272.Nonstarred
