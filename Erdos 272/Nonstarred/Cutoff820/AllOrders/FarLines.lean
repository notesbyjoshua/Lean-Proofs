import Nonstarred.Cutoff820.AllOrders.FarDivisor
import Nonstarred.Cutoff820.AllOrders.SieveCover
namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

variable {P T e : Finset ℕ} {z g d : ℕ}

def NearSite (P : Finset ℕ) (z g : ℕ) : Prop :=
  ∃ x ∈ P, z ≡ x [MOD g] ∧ x ≤ z+5*g ∧ z ≤ x+5*g

theorem sorted_pair (he : e.card = 2) : ∃ x y, x < y ∧ e = {x,y} := by
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp he
  rcases lt_or_gt_of_ne hxy with h|h
  · exact ⟨x,y,h,rfl⟩
  · exact ⟨y,x,h,pair_comm _ _⟩

/-- A chord on the core whose covering progression does not follow
the core lattice has to straddle the unique extra site symmetrically. -/
theorem off_chord (hl : Line P g) (ht : T ⊆ insert z P) (hd : 0 < d)
    (hline : Line T d) (hbad : ¬g ∣ d) {x y : ℕ} (hxy : x < y)
    (hx : x ∈ P) (hy : y ∈ P) (ha : x ∈ T) (hb : y ∈ T) :
    x+d = z ∧ z+d = y := by
  have hh := hline x ha y hb
  have hs := Nat.le_of_dvd (by omega : 0 < y-x) ((Nat.modEq_iff_dvd' hxy.le).mp hh.residue)
  have h₁ : x ≡ x+d [MOD d] := by simp [Nat.ModEq]
  have h₂ : y-d ≡ y [MOD d] := (Nat.modEq_iff_dvd' (Nat.sub_le y d)).mpr
    (by rw [show y-(y-d) = d by omega])
  constructor
  · apply (mem_insert.mp (ht (hh.fill _ (by omega) (by omega) h₁))).resolve_right
    intro hm
    have := (Nat.modEq_iff_dvd' (Nat.le_add_right x d)).mp (hl x hx _ hm).residue
    exact hbad (by simpa using this)
  · have ht' := mem_insert.mp (ht (hh.fill _ (by omega) (by omega) (hh.residue.trans h₂.symm)))
    have he : y-d = z := ht'.resolve_right (by
      intro hm
      have := (Nat.modEq_iff_dvd' (Nat.sub_le y d)).mp (hl _ hm y hy).residue
      rw [show y-(y-d) = d by omega] at this
      exact hbad this)
    omega

theorem far_step (hfar : ¬NearSite P z g) (ht : T ⊆ insert z P)
    (hd : 0 < d) (hline : Line T d) (hz : z ∈ T) (hzp : z ∉ P)
    {x : ℕ} (hx : x ∈ P) (ha : x ∈ T) (hdiv : g ∣ d) :
    ∃ p, Loss.keep true p ∧ g*p ∣ d := by
  have hn : z ≠ x := by rintro rfl; contradiction
  have hbig : 5*g < d := by
    by_contra! hsmall
    apply hfar
    rcases lt_or_gt_of_ne hn with h|h
    · have hr := hline z hz x ha
      have := Nat.le_of_dvd (by omega : 0 < x-z) ((Nat.modEq_iff_dvd' h.le).mp hr.residue)
      have hmod : z ≡ z+d [MOD d] := by simp [Nat.ModEq]
      have he := mem_insert.mp (ht (hr.fill _ (by omega) (by omega) hmod))
      exact ⟨z+d,he.resolve_left (by omega),hmod.of_dvd hdiv,by omega,by omega⟩
    · have hr := hline x ha z hz
      have := Nat.le_of_dvd (by omega : 0 < z-x) ((Nat.modEq_iff_dvd' h.le).mp hr.residue)
      have hmod : z-d ≡ z [MOD d] := (Nat.modEq_iff_dvd' (Nat.sub_le z d)).mpr
        (by rw [show z-(z-d)=d by omega])
      have he := mem_insert.mp (ht (hr.fill _ (by omega) (by omega) (hr.residue.trans hmod.symm)))
      exact ⟨z-d,he.resolve_left (by omega),hmod.symm.of_dvd hdiv,by omega,by omega⟩
  obtain ⟨q,rfl⟩ := hdiv
  have hq : 6 ≤ q := by
    by_contra! hh
    have := Nat.mul_le_mul_left g (show q ≤ 5 by omega)
    linarith
  obtain ⟨p,hp,hpd⟩ := Loss.far_divisor q hq
  exact ⟨p,hp,Nat.mul_dvd_mul_left _ hpd⟩

#print axioms off_chord
#print axioms far_step
end Erdos272.Nonstarred.Cutoff820.AllOrders
