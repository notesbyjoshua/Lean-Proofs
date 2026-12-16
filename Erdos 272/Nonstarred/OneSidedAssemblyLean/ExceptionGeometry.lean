import Nonstarred.OneSidedAssemblyLean.PrimeWitnessGeometry
import Nonstarred.CenterCountsLean.GapCore
import Nonstarred.OneSidedAllocationLean.OffsetRectangles

namespace Erdos272.Nonstarred

open Finset

private theorem contains_anchor_hull {A : Finset ℕ} {c b x y z : ℕ}
    (h : ¬ hittingDefect A {b} c)
    (hxy : x < y) (hyz : y < z) (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (hc : c ∈ ({x,y,z} : Finset ℕ)) (hb : b ∈ ({x,y,z} : Finset ℕ)) :
    tripleHull x y z ⊆ A := by
  by_contra hh
  exact h ⟨x,y,z,⟨hxy,hyz,hx,hy,hz,hh⟩,hc,b,mem_inter.mpr ⟨hb,by simp⟩⟩

theorem right_anchor_generated_run_of_hulls {A : Finset ℕ} {c b x : ℕ}
    (hc : c ∈ A) (hb : b ∈ A) (hcb : c < b)
    (hleft : x < c → tripleHull x c b ⊆ A)
    (hmiddle : c < x → x < b → tripleHull c x b ⊆ A)
    (hright : b < x → tripleHull c b x ⊆ A) :
    positiveRun A c b ((b-c).gcd (offsetMagnitude c x)) := by
  have hRight (hx : c ≤ x) : offsetMagnitude c x = x-c := by unfold offsetMagnitude; omega
  have hLeft (hx : x ≤ c) : offsetMagnitude c x = c-x := by unfold offsetMagnitude; omega
  intro y hy hdy
  obtain ⟨hcy,hyb⟩ := mem_Icc.mp hy
  rcases lt_trichotomy x c with hxc | hxc | hcx
  · have hsub := hleft hxc
    apply hsub
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hyb⟩,?_⟩
    change (c-x).gcd (b-x) ∣ y-x
    rw [show b-x = (b-c)+(c-x) by omega,Nat.gcd_add_self_right]
    rw [hLeft hxc.le,Nat.gcd_comm] at hdy
    have hg := Nat.gcd_dvd_left (c-x) (b-c)
    have he : y-x = (c-x)+(y-c) := by omega
    rw [he]
    exact Nat.dvd_add hg hdy
  · rw [hxc] at hdy
    simp only [offsetMagnitude,sub_self,Int.natAbs_zero,Nat.gcd_zero_right] at hdy
    by_cases he : y = c
    · exact he.symm ▸ hc
    · have hle := Nat.le_of_dvd (show 0 < y-c by omega) hdy
      have he' : y = b := by omega
      exact he'.symm ▸ hb
  · rw [hRight hcx.le] at hdy
    rcases lt_trichotomy x b with hxb | hxb | hbx
    · have hsub := hmiddle hcx hxb
      exact hsub (mem_filter.mpr ⟨hy,by simpa only [Nat.gcd_comm] using hdy⟩)
    · rw [hxb,Nat.gcd_self] at hdy
      by_cases he : y = c
      · exact he.symm ▸ hc
      · have hle := Nat.le_of_dvd (show 0 < y-c by omega) hdy
        have he' : y = b := by omega
        exact he'.symm ▸ hb
    · have hsub := hright hbx
      exact hsub (mem_filter.mpr ⟨mem_Icc.mpr ⟨hcy,hyb.trans hbx.le⟩,hdy⟩)

theorem right_anchor_generated_run {A : Finset ℕ} {c b x : ℕ}
    (h : ¬ hittingDefect A {b} c) (hc : c ∈ A) (hb : b ∈ A) (hcb : c < b)
    (hx : x ∈ A) :
    positiveRun A c b ((b-c).gcd (offsetMagnitude c x)) := by
  exact right_anchor_generated_run_of_hulls hc hb hcb
    (fun hxc => contains_anchor_hull h hxc hcb hx hc hb (by simp) (by simp))
    (fun hcx hxb => contains_anchor_hull h hcx hxb hc hx hb (by simp) (by simp))
    (fun hbx => contains_anchor_hull h hcb hbx hc hb hx (by simp) (by simp))

theorem right_anchor_exception_or_hit {A : Finset ℕ} {c b : ℕ}
    (hA : ¬ NonemptyAP A) (hc : c ∈ A) (hb : b ∈ A) (hcb : c < b) :
    hittingDefect A {b} c ∨
      (∃ x y, RootPairDefect A c x y ∧
        ((offsetMagnitude c x ∣ offsetMagnitude c y) ∨
          (offsetMagnitude c y ∣ offsetMagnitude c x))) ∨
      (∃ g p q, 0 < g ∧ Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ g*p*q ∣ b-c ∧
        p ≤ A.card ∧ q ≤ A.card ∧ DefectiveTriple A c (c+g*p) (c+g*q)) := by
  classical
  by_cases hhit : hittingDefect A {b} c
  · exact Or.inl hhit
  right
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
    by_cases he : y = c
    · exact he.symm ▸ hc
    · have hle := Nat.le_of_dvd (show 0 < y-c by omega) hy'
      have he' : y = b := by dsimp [m] at hle; omega
      exact he'.symm ▸ hb
  by_cases hclosed : ∀ d ∈ D, ∀ e ∈ D, d.gcd e ∈ D
  · left
    let d := D.min' ⟨m,hmD⟩
    have hdD : d ∈ D := min'_mem _ _
    have hd₀ : 0 < d := Nat.pos_of_dvd_of_pos (hD.mp hdD).1 hm
    have hdv (e : ℕ) (he : e ∈ D) : d ∣ e := by
      have hle := min'_le D _ (hclosed d hdD e he)
      have hge := Nat.gcd_le_left e hd₀
      have hg : d.gcd e = d := le_antisymm hge hle
      exact hg ▸ Nat.gcd_dvd_right d e
    have hlat (x : ℕ) (hx : x ∈ A) : d ∣ offsetMagnitude c x := by
      let g := m.gcd (offsetMagnitude c x)
      have hg : g ∈ D := hD.mpr ⟨Nat.gcd_dvd_left _ _,
        right_anchor_generated_run hhit hc hb hcb hx⟩
      exact (hdv g hg).trans (Nat.gcd_dvd_right _ _)
    have hdle := Nat.le_of_dvd hm (hD.mp hdD).1
    have hdA : c+d ∈ A := (hD.mp hdD).2 _ (mem_Icc.mpr ⟨by omega,by dsimp [m] at hdle; omega⟩)
      (by simp)
    have hgap : ∀ x ∈ A, c < x → x < c+d → False := by
      intro x hx hl hu
      have hx' := hlat x hx
      have he : offsetMagnitude c x = x-c := by unfold offsetMagnitude; omega
      rw [he] at hx'
      have hle := Nat.le_of_dvd (show 0 < x-c by omega) hx'
      omega
    let G := gapCore A c (c+d)
    have hG : G ⊆ A := filter_subset _ _
    have hAP : NonemptyAP G := by
      obtain ⟨a,k,hk,hr⟩ := gapCore_is_progression hc hdA (by omega) hgap
      exact ⟨a,c+d-c,k,by omega,hk,hr⟩
    have hx : (A \ G).Nonempty := by
      by_cases hz : (A \ G).Nonempty
      · exact hz
      exfalso
      apply hA
      have hAG : A ⊆ G := by
        intro x hx
        by_contra hh
        exact hz ⟨x,mem_sdiff.mpr ⟨hx,hh⟩⟩
      rwa [subset_antisymm hG hAG] at hAP
    obtain ⟨x,hx⟩ := hx
    obtain ⟨hxA,hxG⟩ := mem_sdiff.mp hx
    have hdOff : offsetMagnitude c (c+d) = d := by unfold offsetMagnitude; omega
    rcases outside_gapCore_defective hxA hc hdA (by omega) hgap hxG with h | h
    · refine ⟨x,c+d,⟨h.1.trans h.2.1,x,c,c+d,h,insert_comm _ _ _⟩,Or.inr ?_⟩
      rw [hdOff]; exact hlat x hxA
    · refine ⟨c+d,x,⟨h.2.1,c,c+d,x,h,rfl⟩,Or.inl ?_⟩
      rw [hdOff]; exact hlat x hxA
  · right
    push_neg at hclosed
    obtain ⟨d,hD₁,e,hD₂,hmiss⟩ := hclosed
    obtain ⟨hd,h₁⟩ := hD.mp hD₁
    obtain ⟨he,h₂⟩ := hD.mp hD₂
    have hg := (Nat.gcd_dvd_left d e).trans hd
    exact prime_obstruction_supplies_private_witness hhit hc hb hcb h₁ h₂ hd he
      (fun h => hmiss (hD.mpr ⟨hg,h⟩))

#print axioms right_anchor_exception_or_hit

end Erdos272.Nonstarred
