import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Finset.Max

namespace Erdos272.Nonstarred

open Finset

theorem prime_obstruction_on_divisors {b d₁ d₂ : ℕ} (hb : b ≠ 0)
    (D : ℕ → Prop)
    (hup : ∀ {d e : ℕ}, D d → d ∣ e → e ∣ b → D e)
    (h₁ : D d₁) (h₂ : D d₂) (hb₁ : d₁ ∣ b) (hb₂ : d₂ ∣ b)
    (hmiss : ¬ D (d₁.gcd d₂)) :
    ∃ g p q : ℕ, g ∣ b ∧ ¬ D g ∧ Nat.Prime p ∧ Nat.Prime q ∧ p ≠ q ∧
      D (g*p) ∧ D (g*q) ∧ g*p*q ∣ b := by
  classical
  let k := d₁.gcd d₂
  let M := b.divisors.filter fun g => k ∣ g ∧ ¬ D g
  have hk : k ∣ b := (Nat.gcd_dvd_left d₁ d₂).trans hb₁
  have hM : M.Nonempty := ⟨k,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hk,hb⟩,dvd_rfl,hmiss⟩⟩
  let g := M.max' hM
  have hg : g ∈ M := max'_mem M hM
  obtain ⟨hgb,hkg,hgD⟩ := mem_filter.mp hg
  have hgb' := (Nat.mem_divisors.mp hgb).1
  have hpos {d : ℕ} (hd : d ∣ b) : d ≠ 0 := by rintro rfl; exact hb (zero_dvd_iff.mp hd)
  have hg0 := hpos hgb'
  have hd₁ := hpos hb₁
  have hd₂ := hpos hb₂
  have hk0 := hpos hk
  have hnot {d : ℕ} (hd : D d) : ¬ d ∣ g := fun h => hgD (hup hd h hgb')
  have hex {d : ℕ} (hd : d ≠ 0) (hnot : ¬ d ∣ g) :
      ∃ p, Nat.Prime p ∧ g.factorization p < d.factorization p := by
    rw [← Nat.factorization_le_iff_dvd hd hg0] at hnot
    change ¬ ∀ p, d.factorization p ≤ g.factorization p at hnot
    push_neg at hnot
    obtain ⟨p,hp⟩ := hnot
    refine ⟨p,?_,hp⟩
    by_contra h
    rw [Nat.factorization_eq_zero_of_non_prime d h] at hp
    omega
  obtain ⟨p,hp,hpg⟩ := hex hd₁ (hnot h₁)
  obtain ⟨q,hq,hqg⟩ := hex hd₂ (hnot h₂)
  have hpq : p ≠ q := by
    intro he
    subst q
    have hle := (Nat.factorization_le_iff_dvd hk0 hg0).mpr hkg p
    change (d₁.gcd d₂).factorization p ≤ g.factorization p at hle
    rw [Nat.factorization_gcd hd₁ hd₂] at hle
    change min (d₁.factorization p) (d₂.factorization p) ≤ g.factorization p at hle
    omega
  have hgp {r : ℕ} (hr : Nat.Prime r) (hfr : g.factorization r < b.factorization r) :
      g*r ∣ b := by
    apply (Nat.factorization_le_iff_dvd (mul_ne_zero hg0 hr.ne_zero) hb).mp
    rw [Nat.factorization_mul hg0 hr.ne_zero,hr.factorization]
    intro i
    have hi := (Nat.factorization_le_iff_dvd hg0 hb).mpr hgb' i
    by_cases he : r = i
    · subst i
      simpa using hfr
    · simpa [Finsupp.single_apply,he] using hi
  have hpb := hpg.trans_le ((Nat.factorization_le_iff_dvd hd₁ hb).mpr hb₁ p)
  have hqb := hqg.trans_le ((Nat.factorization_le_iff_dvd hd₂ hb).mpr hb₂ q)
  have hgp' := hgp hp hpb
  have hgq' := hgp hq hqb
  have hcover {r : ℕ} (hr : Nat.Prime r) (h : g*r ∣ b) : D (g*r) := by
    by_cases hD : D (g*r)
    · exact hD
    exfalso
    have hm : g*r ∈ M := mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨h,hb⟩,hkg.trans (dvd_mul_right g r),hD⟩
    have hle := le_max' M _ hm
    have hlt : g < g*r := by
      simpa using Nat.mul_lt_mul_of_pos_left (show 1 < r from hr.one_lt) (Nat.pos_of_ne_zero hg0)
    exact (not_lt_of_ge hle) hlt
  refine ⟨g,p,q,hgb',hgD,hp,hq,hpq,hcover hp hgp',hcover hq hgq',?_⟩
  apply (Nat.factorization_le_iff_dvd (mul_ne_zero (mul_ne_zero hg0 hp.ne_zero) hq.ne_zero) hb).mp
  rw [Nat.factorization_mul (mul_ne_zero hg0 hp.ne_zero) hq.ne_zero,
    Nat.factorization_mul hg0 hp.ne_zero,hp.factorization,hq.factorization]
  intro i
  have hi := (Nat.factorization_le_iff_dvd hg0 hb).mpr hgb' i
  by_cases hpi : p = i
  · subst i
    simpa [Finsupp.single_apply,Ne.symm hpq] using hpb
  by_cases hqi : q = i
  · subst i
    simpa [Finsupp.single_apply,hpq] using hqb
  simpa [Finsupp.single_apply,hpi,hqi] using hi

#print axioms prime_obstruction_on_divisors

end Erdos272.Nonstarred
