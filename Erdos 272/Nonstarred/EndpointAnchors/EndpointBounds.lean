import Nonstarred.TransversalReduction
import Mathlib.Data.Nat.Totient

namespace Erdos272.Nonstarred

open Finset
open scoped BigOperators

private theorem mem_ap_bounds {A : Finset ℕ} {a d k x : ℕ} (hd : 0 < d) (hk : 0 < k)
    (hA : ∀ y : ℕ, y ∈ A ↔ ∃ i < k, y = a + i*d) :
    x ∈ A ↔ a ≤ x ∧ x ≤ a+(k-1)*d ∧ d ∣ x-a := by
  rw [hA]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨by omega, Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega)) a, ⟨i, ?_⟩⟩
    rw [Nat.add_sub_cancel_left, Nat.mul_comm]
  · rintro ⟨hlo,hhi,i,hi⟩
    have hx : x = a+i*d := by
      rw [Nat.mul_comm]
      omega
    rw [hx] at hhi
    have hmul : i*d ≤ (k-1)*d := by omega
    have hindex := Nat.le_of_mul_le_mul_right hmul hd
    exact ⟨i, by omega, hx⟩

theorem nonemptyAP_inter {A B : Finset ℕ} (hA : NonemptyAP A) (hB : NonemptyAP B)
    (hne : (A ∩ B).Nonempty) : NonemptyAP (A ∩ B) := by
  obtain ⟨a,d,k,hd,hk,ha⟩ := hA
  obtain ⟨b,e,m,he,hm,hb⟩ := hB
  let lo := (A ∩ B).min' hne
  let hi := (A ∩ B).max' hne
  have hlo : lo ∈ A ∩ B := min'_mem _ hne
  have hhi : hi ∈ A ∩ B := max'_mem _ hne
  obtain ⟨hloa,_,hld⟩ := (mem_ap_bounds hd hk ha).mp (mem_inter.mp hlo).1
  obtain ⟨hlob,_,hle⟩ := (mem_ap_bounds he hm hb).mp (mem_inter.mp hlo).2
  obtain ⟨_,hhia,_⟩ := (mem_ap_bounds hd hk ha).mp (mem_inter.mp hhi).1
  obtain ⟨_,hhib,_⟩ := (mem_ap_bounds he hm hb).mp (mem_inter.mp hhi).2
  have mem_inter_period (x : ℕ) :
      x ∈ A ∩ B ↔ lo ≤ x ∧ x ≤ hi ∧ d.lcm e ∣ x-lo := by
    constructor
    · intro hx
      have hlx : lo ≤ x := min'_le _ x hx
      obtain ⟨hxa,_,hxd⟩ := (mem_ap_bounds hd hk ha).mp (mem_inter.mp hx).1
      obtain ⟨hxb,_,hxe⟩ := (mem_ap_bounds he hm hb).mp (mem_inter.mp hx).2
      refine ⟨hlx, le_max' _ x hx, Nat.lcm_dvd ?_ ?_⟩
      · have heq : x-lo = (x-a)-(lo-a) := by omega
        rw [heq]
        exact Nat.dvd_sub hxd hld
      · have heq : x-lo = (x-b)-(lo-b) := by omega
        rw [heq]
        exact Nat.dvd_sub hxe hle
    · rintro ⟨hlx,hxh,hdiv⟩
      refine mem_inter.mpr ⟨(mem_ap_bounds hd hk ha).mpr ⟨by omega, by omega, ?_⟩,
        (mem_ap_bounds he hm hb).mpr ⟨by omega, by omega, ?_⟩⟩
      · have heq : x-a = (x-lo)+(lo-a) := by omega
        rw [heq]
        exact Nat.dvd_add ((Nat.dvd_lcm_left d e).trans hdiv) hld
      · have heq : x-b = (x-lo)+(lo-b) := by omega
        rw [heq]
        exact Nat.dvd_add ((Nat.dvd_lcm_right d e).trans hdiv) hle
  obtain ⟨hlohi,_,j,hj⟩ := (mem_inter_period hi).mp hhi
  have hi_eq : hi = lo+j*(d.lcm e) := by
    rw [Nat.mul_comm]
    omega
  refine ⟨lo,d.lcm e,j+1,Nat.lcm_pos hd he,by omega,?_⟩
  intro x
  rw [mem_inter_period x, hi_eq]
  constructor
  · rintro ⟨hl,hu,i,hi⟩
    have hx : x = lo+i*(d.lcm e) := by
      rw [Nat.mul_comm]
      omega
    rw [hx] at hu
    have hm : i*(d.lcm e) ≤ j*(d.lcm e) := by omega
    have hindex := Nat.le_of_mul_le_mul_right hm (Nat.lcm_pos hd he)
    exact ⟨i, by omega, hx⟩
  · rintro ⟨i,hi,rfl⟩
    refine ⟨by omega, Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _, i, ?_⟩
    rw [Nat.add_sub_cancel_left, Nat.mul_comm]

theorem ap_subset_mem_or_disjoint {n : ℕ} {F : Finset (Finset ℕ)} {A T : Finset ℕ}
    (hF : Admissible n F) (hc : Compressed F) (hA : A ∈ F) (hT : NonemptyAP T)
    (hsub : T ⊆ A) : T ∈ F ∨ ∃ B ∈ F, Disjoint T B := by
  by_cases hmem : T ∈ F
  · exact Or.inl hmem
  right
  by_contra! hdis
  have hne : T ≠ A := fun h => hmem (h.symm ▸ hA)
  apply hmem
  refine hc A hA T (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hne⟩)
    (nonempty_iff_ne_empty.mpr (nonemptyAP_ne_empty hT)) ?_
  intro B hB hBA
  have heq : T ∩ (A ∩ B) = T ∩ B := by
    ext x
    simp only [mem_inter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,hsub h.1,h.2⟩⟩
  rw [← heq]
  apply nonemptyAP_inter hT (hF.1.1.2 A hA B hB hBA.symm)
  rw [heq]
  exact not_disjoint_iff_nonempty_inter.mp (hdis B hB)

def endpointDefect (q : ℕ) : ℕ := ∑ i ∈ range q, ((i+1).totient-1)

theorem totient_sum_eq_defect_add (q : ℕ) :
    (∑ i ∈ range q, (i+1).totient) = endpointDefect q + q := by
  induction q with
  | zero => simp [endpointDefect]
  | succ q ih =>
    simp only [endpointDefect, sum_range_succ] at *
    have h : 0 < (q+1).totient := Nat.totient_pos.mpr (Nat.succ_pos q)
    omega

theorem endpointDefect_mono : Monotone endpointDefect :=
  monotone_nat_of_le_succ fun q => by
    simp only [endpointDefect, sum_range_succ]
    omega

theorem endpoint_line_slack {extent forced demand : ℕ}
    (hdemand : demand ≤ extent-2) :
    endpointDefect forced + demand ≤ endpointDefect (max extent forced) + (max extent forced-2) := by
  have h := endpointDefect_mono (le_max_right extent forced)
  have h' := Nat.sub_le_sub_right (le_max_left extent forced) 2
  omega

theorem adjacent_centre_slack {m m' f f' deficit paths slack : ℕ}
    (hdef : m+m' ≤ f+f'+deficit) (hpath : f+f' ≤ paths+1)
    (hslack : slack+m = 2*deficit+paths) :
    deficit+m' ≤ slack+1 := by omega

#print axioms nonemptyAP_inter
#print axioms ap_subset_mem_or_disjoint
#print axioms totient_sum_eq_defect_add
#print axioms endpointDefect_mono
#print axioms endpoint_line_slack
#print axioms adjacent_centre_slack

end Erdos272.Nonstarred
