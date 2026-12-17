import Nonstarred.Cutoff820.IncomparableSteps

namespace Erdos272.Nonstarred.Cutoff820

open Finset

def RunsGcdClosed (A : Finset ℕ) (u v : ℕ) : Prop :=
  ∀ d e, d ∣ v-u → e ∣ v-u → positiveRun A u v d → positiveRun A u v e →
    positiveRun A u v (d.gcd e)

structure ExteriorWitness (A : Finset ℕ) (u v d z : ℕ) : Prop where
  step_pos : 0 < d
  step_dvd : d ∣ v-u
  run : positiveRun A u v d
  site_mem : z ∈ A
  outside : z < u ∨ v < z
  offset_dvd : d ∣ offsetMagnitude u z
  gcd_gt : d < (v-u).gcd (offsetMagnitude u z)
  triple : DefectiveTriple A z u (u+d) ∨ DefectiveTriple A u (u+d) z

theorem right_offset {u z : ℕ} (h : u ≤ z) : offsetMagnitude u z = z-u := by
  unfold offsetMagnitude
  omega

theorem left_offset {u z : ℕ} (h : z ≤ u) : offsetMagnitude u z = u-z := by
  unfold offsetMagnitude
  omega

theorem gcd_left_hull {u v z : ℕ} (hzu : z ≤ u) (huv : u ≤ v) :
    (u-z).gcd (v-z) = (v-u).gcd (u-z) := by
  rw [show v-z = (v-u)+(u-z) by omega,Nat.gcd_add_self_right,Nat.gcd_comm]

private theorem left_anchor_hull {A : Finset ℕ} {u v z : ℕ}
    (hno : ¬ PairHasDefect A u v) (huv : u < v) (hzu : z < u)
    (hu : u ∈ A) (hv : v ∈ A) (hz : z ∈ A) : tripleHull z u v ⊆ A :=
  Classical.byContradiction (fun h => hno ⟨z,Or.inl ⟨hzu,huv,hz,hu,hv,h⟩⟩)

private theorem right_anchor_hull {A : Finset ℕ} {u v z : ℕ}
    (hno : ¬ PairHasDefect A u v) (huv : u < v) (hvz : v < z)
    (hu : u ∈ A) (hv : v ∈ A) (hz : z ∈ A) : tripleHull u v z ⊆ A :=
  Classical.byContradiction (fun h => hno ⟨z,Or.inr (Or.inr ⟨huv,hvz,hu,hv,hz,h⟩)⟩)

theorem gcd_closed_exterior_witness {A : Finset ℕ} {u v : ℕ}
    (huv : u < v) (hu : u ∈ A) (hv : v ∈ A) (hNA : ¬ NonemptyAP A)
    (hno : ¬ PairHasDefect A u v) (hclosed : RunsGcdClosed A u v) :
    ∃ d z, ExteriorWitness A u v d z := by
  classical
  let m := v-u
  let M := m.divisors.filter (positiveRun A u v)
  have hm : 0 < m := by dsimp [m]; omega
  have hM {d : ℕ} : d ∈ M ↔ d ∣ m ∧ positiveRun A u v d := by
    simp [M,Nat.mem_divisors,hm.ne']
  have hR x (hx : x ∈ A) : m.gcd (offsetMagnitude u x) ∈ M :=
    hM.mpr ⟨Nat.gcd_dvd_left _ _,right_anchor_generated_run
      (no_hitting_of_no_pair_defect huv hno) hu hv huv hx⟩
  have hnM : M.Nonempty := ⟨_,hR u hu⟩
  let d := M.min' hnM
  obtain ⟨hd,hr⟩ := hM.mp (min'_mem M hnM)
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hm
  have hdv e (he : e ∈ M) : d ∣ e := by
    obtain ⟨hem,her⟩ := hM.mp he
    have hc := hclosed d e hd hem hr her
    have hle := min'_le M _ (hM.mpr ⟨(Nat.gcd_dvd_left d e).trans hd,hc⟩)
    have hg : d.gcd e = d := le_antisymm (Nat.gcd_le_left e hdpos) hle
    exact hg ▸ Nat.gcd_dvd_right d e
  have hlat x (hx : x ∈ A) : d ∣ offsetMagnitude u x :=
    (hdv _ (hR x hx)).trans (Nat.gcd_dvd_right _ _)
  have hdu : u+d ≤ v := by have := Nat.le_of_dvd hm hd; dsimp [m] at this; omega
  have hnext : u+d ∈ A := hr _ (mem_Icc.mpr ⟨by omega,hdu⟩) (by
    change d ∣ u+d-u
    simp)
  have hgap x (hx : x ∈ A) (hl : u < x) (hh : x < u+d) : False := by
    have hz := hlat x hx
    rw [right_offset hl.le] at hz
    have := Nat.le_of_dvd (show 0 < x-u by omega) hz
    omega
  obtain ⟨a,k,hk,hrep⟩ := gapCore_is_progression hu hnext (by omega) hgap
  have hAP : NonemptyAP (gapCore A u (u+d)) :=
    ⟨a,d,k,hdpos,hk,by simpa only [Nat.add_sub_cancel_left] using hrep⟩
  have hmissing : (A \ gapCore A u (u+d)).Nonempty := by
    by_cases h : (A \ gapCore A u (u+d)).Nonempty
    · exact h
    · exact (hNA ((subset_antisymm (filter_subset _ _)
        (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp h))) ▸ hAP)).elim
  obtain ⟨z,hz⟩ := hmissing
  obtain ⟨hzA,hzout⟩ := mem_sdiff.mp hz
  have hdef := outside_gapCore_defective hzA hu hnext (by omega : u < u+d) hgap hzout
  let g := m.gcd (offsetMagnitude u z)
  have hdg : d ∣ g := hdv _ (hR z hzA)
  have hg : 0 < g := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left _ _) hm
  have hlt : d < g := by
    refine lt_of_le_of_ne (Nat.le_of_dvd hg hdg) ?_
    intro he
    rcases hdef with hl | hh
    · have hzu := hl.1
      have hond : d ∣ u-z := by simpa only [left_offset hzu.le] using hlat z hzA
      apply hl.2.2.2.2.2
      intro x hx
      obtain ⟨hi,hx⟩ := mem_filter.mp hx
      have hgcd : (u-z).gcd (u+d-z) = d := by
        rw [gcd_left_hull hzu.le (by omega),Nat.add_sub_cancel_left,Nat.gcd_eq_left_iff_dvd.mpr hond]
      change (u-z).gcd (u+d-z) ∣ x-z at hx
      rw [hgcd] at hx
      apply left_anchor_hull hno huv hzu hu hv hzA
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans hdu⟩,?_⟩
      change (u-z).gcd (v-z) ∣ x-z
      rw [gcd_left_hull hzu.le huv.le]
      have hgg : (v-u).gcd (u-z) = g := by simp only [g,m,left_offset hzu.le]
      rw [hgg,← he]
      exact hx
    · have huz : u < z := hh.1.trans hh.2.1
      have hond : d ∣ z-u := by simpa only [right_offset huz.le] using hlat z hzA
      apply hh.2.2.2.2.2
      intro x hx
      obtain ⟨hi,hx⟩ := mem_filter.mp hx
      change (u+d-u).gcd (z-u) ∣ x-u at hx
      rw [Nat.add_sub_cancel_left,Nat.gcd_eq_left_iff_dvd.mpr hond] at hx
      by_cases hzv : z ≤ v
      · exact hr x (mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans hzv⟩) hx
      · apply right_anchor_hull hno huv (by omega) hu hv hzA
        refine mem_filter.mpr ⟨hi,?_⟩
        change (v-u).gcd (z-u) ∣ x-u
        have hgg : (v-u).gcd (z-u) = g := by simp only [g,m,right_offset huz.le]
        rwa [hgg,← he]
  have hout : z < u ∨ v < z := by
    rcases hdef with hl | hh
    · exact Or.inl hl.1
    · right
      by_contra! hzv
      apply hh.2.2.2.2.2
      intro x hx
      obtain ⟨hi,hx⟩ := mem_filter.mp hx
      have hond : d ∣ z-u := by
        simpa only [right_offset (hh.1.trans hh.2.1).le] using hlat z hzA
      change (u+d-u).gcd (z-u) ∣ x-u at hx
      rw [Nat.add_sub_cancel_left,Nat.gcd_eq_left_iff_dvd.mpr hond] at hx
      exact hr x (mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans hzv⟩) hx
  exact ⟨d,z,hdpos,hd,hr,hzA,hout,hlat z hzA,hlt,hdef⟩

theorem ExteriorWitness.private_of_site {n u v d z : ℕ}
    {F : Finset (Finset ℕ)} {A B : Finset ℕ} (hF : Admissible n F)
    (hA : A ∈ F) (hB : B ∈ F) (h : ExteriorWitness A u v d z)
    (huB : u ∈ B) (hdB : u+d ∈ B) (hzB : z ∈ B) : A = B := by
  by_cases he : A = B
  · exact he
  · rcases h.triple with hl | hr
    · exact (defectiveTriple_private hF.1.1 hA hB he hl ⟨hzB,huB,hdB⟩).elim
    · exact (defectiveTriple_private hF.1.1 hA hB he hr ⟨huB,hdB,hzB⟩).elim

theorem ExteriorWitness.anchor_in_other {u v d z e w : ℕ} {A B : Finset ℕ}
    (huv : u < v) (h : ExteriorWitness A u v d z) (h' : ExteriorWitness B u v e w)
    (hdiv : e ∣ d) : u+d ∈ B := by
  apply h'.run
  · have hd := Nat.le_of_dvd (show 0 < v-u by omega) h.step_dvd
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · simpa only [Nat.add_sub_cancel_left] using hdiv

theorem exterior_witness_collision_incomparable {n u v d e z : ℕ}
    {F : Finset (Finset ℕ)} {A B : Finset ℕ} (hF : Admissible n F)
    (hA : A ∈ F) (hB : B ∈ F) (huv : u < v) (huA : u ∈ A) (huB : u ∈ B)
    (h : ExteriorWitness A u v d z) (h' : ExteriorWitness B u v e z)
    (hne : A ≠ B) : ¬ d ∣ e ∧ ¬ e ∣ d := by
  exact ⟨fun hd => hne (h'.private_of_site hF hB hA huA
    (h'.anchor_in_other huv h hd) h.site_mem).symm,
    fun he => hne (h.private_of_site hF hA hB huB (h.anchor_in_other huv h' he) h'.site_mem)⟩

theorem same_side_same_gcd_exterior_private {n u v d z w : ℕ}
    {F : Finset (Finset ℕ)} {A B : Finset ℕ} (hF : Admissible n F)
    (hA : A ∈ F) (hB : B ∈ F) (huv : u < v)
    (huA : u ∈ A) (hvA : v ∈ A) (huB : u ∈ B) (hvB : v ∈ B)
    (hnoA : ¬ PairHasDefect A u v) (hnoB : ¬ PairHasDefect B u v)
    (h : ExteriorWitness A u v d z) (h' : ExteriorWitness B u v d w)
    (hside : (z < u ↔ w < u))
    (hgcd : (v-u).gcd (offsetMagnitude u z) = (v-u).gcd (offsetMagnitude u w)) :
    A = B := by
  have key {C D : Finset ℕ} {a b : ℕ}
      (hC : C ∈ F) (hD : D ∈ F) (huD : u ∈ D) (hvD : v ∈ D)
      (hnoD : ¬ PairHasDefect D u v) (hCw : ExteriorWitness C u v d a)
      (hDw : ExteriorWitness D u v d b)
      (hcmp : (b ≤ a ∧ a < u) ∨ (v < a ∧ a ≤ b))
      (heg : (v-u).gcd (offsetMagnitude u a) = (v-u).gcd (offsetMagnitude u b)) :
      C = D := by
    have hdD := hCw.anchor_in_other huv hDw (dvd_refl _)
    apply hCw.private_of_site hF hC hD huD hdD
    rcases hcmp with ⟨hle,hlu⟩ | ⟨hlv,hle⟩
    · have hbu : b < u := hle.trans_lt hlu
      apply left_anchor_hull hnoD huv hbu huD hvD hDw.site_mem
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hle,by omega⟩,?_⟩
      change (u-b).gcd (v-b) ∣ a-b
      rw [gcd_left_hull hbu.le huv.le]
      have he' : (v-u).gcd (u-a) = (v-u).gcd (u-b) := by
        simpa only [left_offset hlu.le,left_offset hbu.le] using heg
      have hd₁ := Nat.gcd_dvd_right (v-u) (u-b)
      have hd₂ : (v-u).gcd (u-b) ∣ u-a := he' ▸ Nat.gcd_dvd_right (v-u) (u-a)
      rw [show a-b = (u-b)-(u-a) by omega]
      exact Nat.dvd_sub hd₁ hd₂
    · have hbv := hlv.trans_le hle
      apply right_anchor_hull hnoD huv hbv huD hvD hDw.site_mem
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hle⟩,?_⟩
      change (v-u).gcd (b-u) ∣ a-u
      have he' : (v-u).gcd (a-u) = (v-u).gcd (b-u) := by
        simpa only [right_offset (huv.trans hlv).le,right_offset (huv.trans hbv).le] using heg
      rw [← he']
      exact Nat.gcd_dvd_right _ _
  rcases h.outside with hl | hr
  · have hw := hside.mp hl
    rcases le_total w z with hle | hle
    · exact key hA hB huB hvB hnoB h h' (Or.inl ⟨hle,hl⟩) hgcd
    · exact (key hB hA huA hvA hnoA h' h (Or.inl ⟨hle,hw⟩) hgcd.symm).symm
  · have hw : v < w := h'.outside.resolve_left (fun hw => (by have := hside.mpr hw; omega : False))
    rcases le_total z w with hle | hle
    · exact key hA hB huB hvB hnoB h h' (Or.inr ⟨hr,hle⟩) hgcd
    · exact (key hB hA huA hvA hnoA h' h (Or.inr ⟨hw,hle⟩) hgcd.symm).symm

theorem prime_obstruction_excludes_finer_exterior_step {n u v d z g p q : ℕ}
    {F : Finset (Finset ℕ)} {A B : Finset ℕ} (hF : Admissible n F)
    (hA : A ∈ F) (hB : B ∈ F) (hne : A ≠ B) (huv : u < v)
    (hp : 0 < p) (hq : 0 < q) (hprod : g*p*q ∣ v-u)
    (hdef : DefectiveTriple A u (u+g*p) (u+g*q))
    (h : ExteriorWitness B u v d z) : ¬ d ∣ g := by
  intro hd
  have hle := Nat.le_of_dvd (show 0 < v-u by omega) hprod
  have hp' := (Nat.le_mul_of_pos_right (g*p) hq).trans hle
  have hq' : g*q ≤ v-u := by
    have hle' : g*q*p ≤ v-u := by
      rw [Nat.mul_assoc,Nat.mul_comm q p,← Nat.mul_assoc]; exact hle
    exact (Nat.le_mul_of_pos_right (g*q) hp).trans hle'
  have hmem (r : ℕ) (hr : g*r ≤ v-u) : u+g*r ∈ B := h.run _
    (mem_Icc.mpr ⟨by omega,by omega⟩) (by
      rw [Nat.add_sub_cancel_left]
      exact hd.trans (dvd_mul_right _ _))
  have huB : u ∈ B := h.run _ (mem_Icc.mpr ⟨le_rfl,huv.le⟩) (by simp)
  exact defectiveTriple_private hF.1.1 hA hB hne hdef ⟨huB,hmem p hp',hmem q hq'⟩

#print axioms gcd_closed_exterior_witness
#print axioms same_side_same_gcd_exterior_private
#print axioms prime_obstruction_excludes_finer_exterior_step

end Erdos272.Nonstarred.Cutoff820
