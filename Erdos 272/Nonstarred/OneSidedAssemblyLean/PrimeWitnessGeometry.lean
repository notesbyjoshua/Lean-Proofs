import Nonstarred.RefinedCountingLean.PrimeObstruction
import Nonstarred.OneSidedAllocationLean.PrivateCatalogue

namespace Erdos272.Nonstarred

open Finset

def positiveRun (A : Finset ℕ) (c b d : ℕ) : Prop :=
  ∀ x ∈ Icc c b, d ∣ x-c → x ∈ A

theorem positiveRun_upward {A : Finset ℕ} {c b d e : ℕ}
    (h : positiveRun A c b d) (hde : d ∣ e) :
    positiveRun A c b e := fun x hx he => h x hx (hde.trans he)

theorem hull_for_right_anchor {A : Finset ℕ} {c b x : ℕ}
    (h : ¬ hittingDefect A {b} c) (hc : c ∈ A) (hb : b ∈ A) (hx : x ∈ A)
    (hcx : c < x) (hxb : x < b) : tripleHull c x b ⊆ A := by
  by_contra hh
  apply h
  exact ⟨c,x,b,⟨hcx,hxb,hc,hx,hb,hh⟩,by simp,b,by simp⟩

theorem absent_positive_run_missing_first {A : Finset ℕ} {c b d : ℕ}
    (h : ¬ hittingDefect A {b} c) (hc : c ∈ A) (hb : b ∈ A)
    (hd : 0 < d) (hcb : c < b) (hdb : d ∣ b-c)
    (hmiss : ¬ positiveRun A c b d) : c+d ∉ A := by
  intro hx
  have hle := Nat.le_of_dvd (show 0 < b-c by omega) hdb
  by_cases he : d = b-c
  · apply hmiss
    intro x ht hdx
    obtain ⟨hl,hu⟩ := mem_Icc.mp ht
    by_cases hxc : x = c
    · exact hxc.symm ▸ hc
    · have h := Nat.le_of_dvd (show 0 < x-c by omega) hdx
      have hx' : x = b := by omega
      exact hx'.symm ▸ hb
  · have hsub := hull_for_right_anchor h hc hb hx (show c < c+d by omega) (show c+d < b by omega)
    apply hmiss
    intro x hx' hdx
    apply hsub
    refine mem_filter.mpr ⟨hx',?_⟩
    change (c+d-c).gcd (b-c) ∣ x-c
    rw [Nat.add_sub_cancel_left, Nat.gcd_eq_left_iff_dvd.mpr hdb]
    exact hdx

private theorem run_card_ge_step_factor {A : Finset ℕ} {c b d p : ℕ}
    (h : positiveRun A c b d) (hd : 0 < d) (hp : p*d ≤ b-c)
    (hcb : c ≤ b) : p ≤ A.card := by
  have hmap := card_le_card_of_injOn (fun i : ℕ => c+i*d) (s := range p) (t := A)
    (by
      intro i hi
      have hi' := mem_range.mp hi
      have hi'' := Nat.mul_le_mul_right d hi'.le
      change c+i*d ∈ A
      exact h _ (mem_Icc.mpr ⟨by omega,by omega⟩) (by rw [Nat.add_sub_cancel_left]; exact dvd_mul_left _ _))
    (by
      intro i _ j _ he
      exact (Nat.mul_left_inj hd.ne').mp (Nat.add_left_cancel he))
  simpa only [card_range] using hmap

theorem prime_obstruction_supplies_private_witness_of_missing_first {A : Finset ℕ} {c b d₁ d₂ : ℕ}
    (hc : c ∈ A) (hcb : c < b)
    (hfirst : ∀ g, 0 < g → g ∣ b-c → ¬positiveRun A c b g → c+g ∉ A)
    (h₁ : positiveRun A c b d₁) (h₂ : positiveRun A c b d₂)
    (hb₁ : d₁ ∣ b-c) (hb₂ : d₂ ∣ b-c) (hmiss : ¬ positiveRun A c b (d₁.gcd d₂)) :
    ∃ g p q : ℕ, 0 < g ∧ Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ g*p*q ∣ b-c ∧
      p ≤ A.card ∧ q ≤ A.card ∧ DefectiveTriple A c (c+g*p) (c+g*q) := by
  obtain ⟨g,p,q,hgb,hgD,hp,hq,hne,hgp,hgq,hprod⟩ :=
    prime_obstruction_on_divisors (show b-c ≠ 0 by omega) (positiveRun A c b)
      (fun h hde _ => positiveRun_upward h hde) h₁ h₂ hb₁ hb₂ hmiss
  have hg : 0 < g := Nat.pos_of_dvd_of_pos hgb (by omega)
  have hg' := hfirst g hg hgb hgD
  have hle := Nat.le_of_dvd (show 0 < b-c by omega) hprod
  have hpp : p*(g*q) ≤ b-c := by simpa only [Nat.mul_assoc,Nat.mul_left_comm] using hle
  have hqq : q*(g*p) ≤ b-c := by
    have he : q*(g*p) = g*p*q := by ring
    rw [he]; exact hle
  have hcp := run_card_ge_step_factor hgq (Nat.mul_pos hg hq.pos) hpp hcb.le
  have hcq := run_card_ge_step_factor hgp (Nat.mul_pos hg hp.pos) hqq hcb.le
  have hmem (r : ℕ) (hr : positiveRun A c b (g*r)) (hgb : g*r ≤ b-c) :
      c+g*r ∈ A := hr _ (mem_Icc.mpr ⟨by omega,by omega⟩) (by simp)
  have hgpA := hmem p hgp ((Nat.le_mul_of_pos_right _ hq.pos).trans hle)
  have hgqA := hmem q hgq ((Nat.le_mul_of_pos_right _ hp.pos).trans (by
    simpa only [Nat.mul_assoc,Nat.mul_comm p q] using hle))
  have mk (r s : ℕ) (hr : Nat.Prime r) (hs : Nat.Prime s) (hrs : r < s)
      (hAr : c+g*r ∈ A) (hAs : c+g*s ∈ A) :
      DefectiveTriple A c (c+g*r) (c+g*s) := by
    have hgr := Nat.mul_pos hg hr.pos
    have hlt := Nat.mul_lt_mul_of_pos_left hrs hg
    refine ⟨by omega,by omega,hc,hAr,hAs,?_⟩
    intro hh
    apply hg'
    apply hh
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,?_⟩,?_⟩
    · have := Nat.le_mul_of_pos_right g hs.pos
      omega
    · change (c+g*r-c).gcd (c+g*s-c) ∣ c+g-c
      rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,Nat.gcd_mul_left]
      have hcop : r.Coprime s := (Nat.coprime_primes hr hs).2 hrs.ne
      rw [hcop.gcd_eq_one,mul_one]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ⟨g,p,q,hg,hp,hq,hlt,hprod,hcp,hcq,mk p q hp hq hlt hgpA hgqA⟩
  · have he : g*q*p = g*p*q := by ring
    exact ⟨g,q,p,hg,hq,hp,hlt,he.symm ▸ hprod,hcq,hcp,mk q p hq hp hlt hgqA hgpA⟩

theorem prime_obstruction_supplies_private_witness {A : Finset ℕ} {c b d₁ d₂ : ℕ}
    (h : ¬ hittingDefect A {b} c) (hc : c ∈ A) (hb : b ∈ A) (hcb : c < b)
    (h₁ : positiveRun A c b d₁) (h₂ : positiveRun A c b d₂)
    (hb₁ : d₁ ∣ b-c) (hb₂ : d₂ ∣ b-c) (hmiss : ¬ positiveRun A c b (d₁.gcd d₂)) :
    ∃ g p q : ℕ, 0 < g ∧ Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ g*p*q ∣ b-c ∧
      p ≤ A.card ∧ q ≤ A.card ∧ DefectiveTriple A c (c+g*p) (c+g*q) :=
  prime_obstruction_supplies_private_witness_of_missing_first hc hcb
    (fun _ hg hgb hgD => absent_positive_run_missing_first h hc hb hg hcb hgb hgD)
    h₁ h₂ hb₁ hb₂ hmiss

#print axioms prime_obstruction_supplies_private_witness

end Erdos272.Nonstarred
