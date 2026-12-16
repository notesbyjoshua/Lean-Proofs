import Nonstarred.OneSidedAssemblyLean.ExceptionShapes

namespace Erdos272.Nonstarred

open Finset

theorem right_anchor_runs_gcd_closed {n c b t : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Icc 1 n) (hc : c ∈ A) (hb : b ∈ A) (hcb : c < b) (ht : A.card ≤ t)
    (hno : ¬ ∃ x y, RootPairDefect A c x y ∧ ExceptionalPairShape n c t {x,y})
    {d e : ℕ} (hd : d ∣ b-c) (he : e ∣ b-c)
    (hdR : positiveRun A c b d) (heR : positiveRun A c b e) :
    positiveRun A c b (d.gcd e) := by
  by_contra hh
  have hfirst (g : ℕ) (hg : 0 < g) (hgb : g ∣ b-c)
      (hmiss : ¬ positiveRun A c b g) : c+g ∉ A := by
    intro hx
    have hle := Nat.le_of_dvd (show 0 < b-c by omega) hgb
    by_cases hEq : g = b-c
    · apply hmiss
      intro z hz hgz
      obtain ⟨hl,hu⟩ := mem_Icc.mp hz
      by_cases hz' : z = c
      · exact hz'.symm ▸ hc
      · have hh := Nat.le_of_dvd (show 0 < z-c by omega) hgz
        have hzb : z = b := by omega
        exact hzb.symm ▸ hb
    · have hdef : DefectiveTriple A c (c+g) b := by
        refine ⟨by omega,by omega,hc,hx,hb,?_⟩
        intro hHull
        apply hmiss
        intro z hz hgz
        apply hHull
        refine mem_filter.mpr ⟨hz,?_⟩
        change (c+g-c).gcd (b-c) ∣ z-c
        rwa [Nat.add_sub_cancel_left,Nat.gcd_eq_left_iff_dvd.mpr hgb]
      have hpair : RootPairDefect A c (c+g) b := ⟨hdef.2.1,c,_,_,hdef,rfl⟩
      have hdiv : offsetMagnitude c (c+g) ∣ offsetMagnitude c b := by
        have h₁ : offsetMagnitude c (c+g) = g := by unfold offsetMagnitude; omega
        have h₂ : offsetMagnitude c b = b-c := by unfold offsetMagnitude; omega
        rwa [h₁,h₂]
      exact hno ⟨_,_,hpair,divisible_defective_pair_shape (hA hc) hA hpair (Or.inl hdiv)⟩
  obtain ⟨g,p,q,hg,hp,hq,hpq,hprod,_,hqt,hdef⟩ :=
    prime_obstruction_supplies_private_witness_of_missing_first hc hcb hfirst hdR heR hd he hh
  have hle := Nat.le_of_dvd (show 0 < b-c by omega) hprod
  have hbn := (mem_Icc.mp (hA hb)).2
  exact hno ⟨c+g*p,c+g*q,⟨hdef.2.1,c,_,_,hdef,rfl⟩,
    Or.inr ⟨true,g,p,q,hg,hp,hq,hpq,hqt.trans ht,by dsimp [sideLength]; omega,
      by simp [signedPoint]⟩⟩

#print axioms right_anchor_runs_gcd_closed


theorem right_anchor_minimum_run {n c b t : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Icc 1 n) (hc : c ∈ A) (hb : b ∈ A) (hcb : c < b)
    (ht : A.card ≤ t)
    (hno : ¬ ∃ x y, RootPairDefect A c x y ∧ ExceptionalPairShape n c t {x,y}) :
    ∃ d : ℕ, 0 < d ∧ d ∣ b-c ∧ positiveRun A c b d ∧
      ∀ z ∈ A, ¬d ∣ offsetMagnitude c z →
        RootPairDefect A c (min b z) (max b z) := by
  classical
  let m := b-c
  let D := m.divisors.filter (positiveRun A c b)
  have hm : 0 < m := by dsimp [m]; omega
  have hD {d : ℕ} : d ∈ D ↔ d ∣ m ∧ positiveRun A c b d := by
    simp only [D,mem_filter,Nat.mem_divisors]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hm.ne'⟩,h.2⟩⟩
  have hmD : m ∈ D := by
    apply hD.mpr
    refine ⟨dvd_rfl,?_⟩
    intro y hy hy'
    obtain ⟨hl,hu⟩ := mem_Icc.mp hy
    by_cases hey : y = c
    · exact hey.symm ▸ hc
    · have hle := Nat.le_of_dvd (show 0 < y-c by omega) hy'
      have hey : y = b := by dsimp [m] at hle; omega
      exact hey.symm ▸ hb
  let d := D.min' ⟨m,hmD⟩
  have hdD : d ∈ D := min'_mem _ _
  obtain ⟨hdm,hdR⟩ := hD.mp hdD
  have hd₀ : 0 < d := Nat.pos_of_dvd_of_pos hdm hm
  have hdv (e : ℕ) (he : e ∈ D) : d ∣ e := by
    obtain ⟨hem,heR⟩ := hD.mp he
    have hclosed := right_anchor_runs_gcd_closed hA hc hb hcb ht hno hdm hem hdR heR
    have hle := min'_le D _ (hD.mpr ⟨(Nat.gcd_dvd_left d e).trans hdm,hclosed⟩)
    have hg : d.gcd e = d := le_antisymm (Nat.gcd_le_left e hd₀) hle
    exact hg ▸ Nat.gcd_dvd_right d e
  refine ⟨d,hd₀,hdm,hdR,?_⟩
  intro z hz hzd
  have hbad : ¬ positiveRun A c b ((b-c).gcd (offsetMagnitude c z)) := by
    intro hR
    exact hzd ((hdv _ (hD.mpr ⟨Nat.gcd_dvd_left _ _,hR⟩)).trans (Nat.gcd_dvd_right _ _))
  rcases lt_trichotomy z c with hzc | rfl | hcz
  · rw [min_eq_right (by omega),max_eq_left (by omega)]
    refine ⟨by omega,z,c,b,⟨hzc,hcb,hz,hc,hb,?_⟩,insert_comm _ _ _⟩
    intro hsub
    exact hbad (right_anchor_generated_run_of_hulls hc hb hcb (fun _ => hsub)
      (fun hh => (not_lt_of_ge hzc.le hh).elim) (fun hh => (by omega : False).elim))
  · exfalso
    exact hzd (by simp [offsetMagnitude])
  · rcases lt_trichotomy z b with hzb | hzb | hbz
    · rw [min_eq_right hzb.le,max_eq_left hzb.le]
      refine ⟨hzb,c,z,b,⟨hcz,hzb,hc,hz,hb,?_⟩,rfl⟩
      intro hsub
      exact hbad (right_anchor_generated_run_of_hulls hc hb hcb
        (fun hh => (not_lt_of_ge hcz.le hh).elim) (fun _ _ => hsub)
        (fun hh => (not_lt_of_ge hzb.le hh).elim))
    · exfalso
      have hOff : offsetMagnitude c b = b-c := by unfold offsetMagnitude; omega
      apply hzd
      rw [hzb,hOff]
      exact hdm
    · rw [min_eq_left hbz.le,max_eq_right hbz.le]
      refine ⟨hbz,c,b,z,⟨hcb,hbz,hc,hb,hz,?_⟩,rfl⟩
      intro hsub
      exact hbad (right_anchor_generated_run_of_hulls hc hb hcb
        (fun hh => (not_lt_of_ge hcz.le hh).elim)
        (fun _ hh => (not_lt_of_ge hbz.le hh).elim) (fun _ => hsub))

#print axioms right_anchor_minimum_run


theorem right_anchor_lattice_core {n c b t : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Icc 1 n) (hc : c ∈ A) (hb : b ∈ A) (hcb : c < b)
    (ht : A.card ≤ t)
    (hno : ¬ ∃ x y, RootPairDefect A c x y ∧ ExceptionalPairShape n c t {x,y}) :
    ∃ P : Finset ℕ, ∃ a d k, 0 < d ∧ 0 < k ∧ c ∈ P ∧
      (∀ z, z ∈ P ↔ ∃ i < k, z = a+i*d) ∧
      P = A.filter (fun z => z % d = c % d) ∧
      ∀ z ∈ A \ P, RootPairDefect A c (min b z) (max b z) := by
  classical
  obtain ⟨d,hd,hdm,hR,hout⟩ := right_anchor_minimum_run hA hc hb hcb ht hno
  let P := A.filter (fun z => z % d = c % d)
  let v := c+d
  have hv₁ : c < v := by dsimp [v]; omega
  have hv₂ : v ≤ b := by
    have := Nat.le_of_dvd (show 0 < b-c by omega) hdm
    dsimp [v]; omega
  have hvo : offsetMagnitude c v = d := by dsimp [v,offsetMagnitude]; omega
  have hcP : c ∈ P := mem_filter.mpr ⟨hc,rfl⟩
  have hvA : v ∈ A := hR _ (mem_Icc.mpr ⟨hv₁.le,hv₂⟩) (by simp [v])
  have hvP : v ∈ P := mem_filter.mpr ⟨hvA,offset_dvd_iff_modEq.mp (by simp [hvo])⟩
  have hgap (z : ℕ) (hz : z ∈ P) (hl : c < z) (hu : z < v) : False := by
    have hdz := offset_dvd_iff_modEq.mpr (mem_filter.mp hz).2
    have hz' : offsetMagnitude c z = z-c := by unfold offsetMagnitude; omega
    rw [hz'] at hdz
    have hle := Nat.le_of_dvd (show 0 < z-c by omega) hdz
    dsimp [v] at hu
    omega
  have hleft {z : ℕ} (hz : z ∈ P) (hzlt : z < c) : tripleHull z c v ⊆ P := by
    have hdz := offset_dvd_iff_modEq.mpr (mem_filter.mp hz).2
    have hOff : offsetMagnitude c z = c-z := by unfold offsetMagnitude; omega
    have hdz' : d ∣ c-z := hOff ▸ hdz
    have hg : d ∣ (c-z).gcd (v-z) := by
      apply Nat.dvd_gcd hdz'
      have he : v-z = (c-z)+d := by dsimp [v]; omega
      rw [he]; exact Nat.dvd_add hdz' (dvd_refl _)
    have hs : tripleHull z c v ⊆ A := by
      by_contra hh
      have hdf : RootPairDefect A c z v :=
        ⟨by omega,z,c,v,⟨hzlt,hv₁,(mem_filter.mp hz).1,hc,hvA,hh⟩,insert_comm _ _ _⟩
      exact hno ⟨_,_,hdf,divisible_defective_pair_shape (hA hc) hA hdf
        (Or.inr (by rwa [hvo]))⟩
    intro y hy
    obtain ⟨hi,hyD⟩ := mem_filter.mp hy
    have hyz : z ≤ y := (mem_Icc.mp hi).1
    have hyDiv : d ∣ offsetMagnitude z y := by
      have he : offsetMagnitude z y = y-z := by unfold offsetMagnitude; omega
      rw [he]
      exact hg.trans hyD
    exact mem_filter.mpr ⟨hs hy,(offset_dvd_iff_modEq.mp hyDiv).trans (mem_filter.mp hz).2⟩
  have hright {z : ℕ} (hz : z ∈ P) (hzgt : v < z) : tripleHull c v z ⊆ P := by
    have hdz := offset_dvd_iff_modEq.mpr (mem_filter.mp hz).2
    have hOff : offsetMagnitude c z = z-c := by unfold offsetMagnitude; omega
    have hg : d ∣ (v-c).gcd (z-c) :=
      Nat.dvd_gcd (by simp [v]) (hOff ▸ hdz)
    have hs : tripleHull c v z ⊆ A := by
      by_contra hh
      have hdf : RootPairDefect A c v z :=
        ⟨hzgt,c,v,z,⟨hv₁,hzgt,hc,hvA,(mem_filter.mp hz).1,hh⟩,rfl⟩
      exact hno ⟨_,_,hdf,divisible_defective_pair_shape (hA hc) hA hdf
        (Or.inl (by rwa [hvo]))⟩
    intro y hy
    obtain ⟨hi,hyD⟩ := mem_filter.mp hy
    have hyc : c ≤ y := (mem_Icc.mp hi).1
    have hyDiv : d ∣ offsetMagnitude c y := by
      have he : offsetMagnitude c y = y-c := by unfold offsetMagnitude; omega
      rw [he]
      exact hg.trans hyD
    exact mem_filter.mpr ⟨hs hy,offset_dvd_iff_modEq.mp hyDiv⟩
  have hP : gapCore P c v = P := by
    apply subset_antisymm (filter_subset _ _)
    intro z hz
    apply mem_filter.mpr
    refine ⟨hz,?_⟩
    rcases lt_trichotomy z c with hzlt | rfl | hzgt
    · exact Or.inr (Or.inr (Or.inl ⟨hzlt,hleft hz hzlt⟩))
    · exact Or.inl rfl
    · rcases lt_trichotomy z v with hzv | rfl | hzv
      · exact (hgap z hz hzgt hzv).elim
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨hzv,hright hz hzv⟩))
  obtain ⟨a,k,hk,hr⟩ := gapCore_is_progression hcP hvP hv₁ hgap
  rw [hP,show v-c = d by simp [v]] at hr
  refine ⟨P,a,d,k,hd,hk,hcP,hr,rfl,?_⟩
  intro z hz
  obtain ⟨hzA,hzP⟩ := mem_sdiff.mp hz
  exact hout z hzA (fun hzd => hzP (mem_filter.mpr ⟨hzA,offset_dvd_iff_modEq.mp hzd⟩))

#print axioms right_anchor_lattice_core

end Erdos272.Nonstarred
