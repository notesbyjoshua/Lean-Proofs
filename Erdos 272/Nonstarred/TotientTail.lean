import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.IntervalCases
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

namespace Erdos272.Nonstarred

open Finset

private theorem inverse_square_step {a : ℝ} (ha : 0 < a) :
    1 / (a+3)^2 ≤ (1/a - 1/(a+6))/6 := by
  have hp : 0 < a + 6 := by linarith
  have hq : 0 < (a + 3)^2 := by positivity
  have he : (1/a - 1/(a+6))/6 = 1/(a*(a+6)) := by
    field_simp
    ring
  rw [he]
  apply one_div_le_one_div_of_le (mul_pos ha hp)
  nlinarith

private theorem inverse_square_sum (a : ℝ) (ha : 0 < a) (m : ℕ) :
    (∑ k ∈ range m, 1 / (a + 6*(k : ℝ) + 3)^2) ≤ (1/a - 1/(a + 6*m))/6 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    have hs := inverse_square_step (show 0 < a + 6*(m : ℝ) by positivity)
    have he : a + 6*(m : ℝ) + 6 = a + 6*((m+1 : ℕ) : ℝ) := by push_cast; ring
    rw [he] at hs
    linarith

theorem inverse_square_sieve_tail (m : ℕ) :
    (∑ k ∈ range (m+1), (1 / (6*(k : ℝ)+5)^2 + 1 / (6*(k : ℝ)+7)^2)) ≤ 1/10 := by
  rw [sum_range_succ']
  have h₁ := inverse_square_sum 8 (by norm_num) m
  have h₂ := inverse_square_sum 10 (by norm_num) m
  have h₃ : 0 ≤ (1 : ℝ)/(8+6*(m : ℝ)) := by positivity
  have h₄ : 0 ≤ (1 : ℝ)/(10+6*(m : ℝ)) := by positivity
  simp only [Nat.cast_succ, mul_zero, zero_add, sum_add_distrib]
  have he₁ : ∀ k : ℕ, 6*((k : ℝ)+1)+5 = 8+6*(k : ℝ)+3 := by intro k; ring
  have he₂ : ∀ k : ℕ, 6*((k : ℝ)+1)+7 = 10+6*(k : ℝ)+3 := by intro k; ring
  simp only [he₁, he₂]
  norm_num at h₁ h₂ ⊢
  simp only [one_div] at h₃ h₄
  linarith

def noncoprimeRectangle (l m : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 l ×ˢ Icc 1 m).filter fun p => ¬ p.1.Coprime p.2

private def divisibleRectangle (l m d : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 l ×ˢ Icc 1 m).filter fun p => d ∣ p.1 ∧ d ∣ p.2

private theorem divisibleRectangle_card_le (l m d : ℕ) (hd : 0 < d) :
    (divisibleRectangle l m d).card ≤ (l/d)*(m/d) := by
  rw [← show (Icc 1 (l/d) ×ˢ Icc 1 (m/d)).card = (l/d)*(m/d) by simp [card_product]]
  refine card_le_card_of_injOn (fun p => (p.1/d,p.2/d)) ?_ ?_
  · rintro ⟨u,v⟩ hp
    obtain ⟨hm, hdu, hdv⟩ := mem_filter.mp hp
    obtain ⟨hu,hv⟩ := mem_product.mp hm
    obtain ⟨hu₁, hum⟩ := mem_Icc.mp hu
    obtain ⟨hv₁, hvm⟩ := mem_Icc.mp hv
    refine mem_product.mpr ⟨mem_Icc.mpr ⟨?_, Nat.div_le_div_right hum⟩,
      mem_Icc.mpr ⟨?_, Nat.div_le_div_right hvm⟩⟩
    · exact Nat.div_pos (Nat.le_of_dvd hu₁ hdu) hd
    · exact Nat.div_pos (Nat.le_of_dvd hv₁ hdv) hd
  · rintro ⟨a,b⟩ hp ⟨u,v⟩ hq he
    obtain ⟨_, ha, hb⟩ := mem_filter.mp hp
    obtain ⟨_, hu, hv⟩ := mem_filter.mp hq
    have he₁ := congrArg Prod.fst he
    have he₂ := congrArg Prod.snd he
    change a/d = u/d at he₁
    change b/d = v/d at he₂
    have e₁ := congrArg (· * d) he₁
    have e₂ := congrArg (· * d) he₂
    change a/d*d = u/d*d at e₁
    change b/d*d = v/d*d at e₂
    rw [Nat.div_mul_cancel ha, Nat.div_mul_cancel hu] at e₁
    rw [Nat.div_mul_cancel hb, Nat.div_mul_cancel hv] at e₂
    exact Prod.ext e₁ e₂

private theorem cast_divisibleRectangle_card_le (l m d : ℕ) (hd : 0 < d) :
    ((divisibleRectangle l m d).card : ℝ) ≤ (l : ℝ)*(m : ℝ) * (1/(d : ℝ)^2) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hcount : ((divisibleRectangle l m d).card : ℝ) ≤
      ((l / d : ℕ) : ℝ)*((m / d : ℕ) : ℝ) := by
    exact_mod_cast divisibleRectangle_card_le l m d hd
  have hdiv (k : ℕ) : ((k / d : ℕ) : ℝ) ≤ (k : ℝ)/(d : ℝ) := by
    apply (le_div_iff₀ hd').mpr
    exact_mod_cast Nat.div_mul_le_self k d
  calc
    _ ≤ ((l / d : ℕ) : ℝ)*((m / d : ℕ) : ℝ) := hcount
    _ ≤ ((l : ℝ)/(d : ℝ))*((m : ℝ)/(d : ℝ)) :=
      mul_le_mul (hdiv l) (hdiv m) (by positivity) (by positivity)
    _ = _ := by ring

private theorem prime_sieve_cases {p : ℕ} (hp : p.Prime) :
    p = 2 ∨ p = 3 ∨ ∃ k : ℕ, k ≤ p ∧ (p = 6*k+5 ∨ p = 6*k+7) := by
  by_cases h₂ : 2 ∣ p
  · exact Or.inl ((Nat.dvd_prime hp).mp h₂ |>.resolve_left (by decide)).symm
  by_cases h₃ : 3 ∣ p
  · exact Or.inr (Or.inl ((Nat.dvd_prime hp).mp h₃ |>.resolve_left (by decide)).symm)
  right; right
  have hmod := Nat.mod_add_div p 6
  have hp₂ := hp.two_le
  have hm₂ := Nat.dvd_iff_mod_eq_zero.not.mp h₂
  have hm₃ := Nat.dvd_iff_mod_eq_zero.not.mp h₃
  have hrem : p % 6 = 1 ∨ p % 6 = 5 := by omega
  rcases hrem with h | h
  · exact ⟨p/6-1, by omega, Or.inr (by omega)⟩
  · exact ⟨p/6, by omega, Or.inl (by omega)⟩

theorem noncoprimeRectangle_bound (l m : ℕ) :
    ((noncoprimeRectangle l m).card : ℝ) ≤ (83/180 : ℝ)*((l : ℝ)*(m : ℝ)) := by
  let layer (k : ℕ) := divisibleRectangle l m (6*k+5) ∪ divisibleRectangle l m (6*k+7)
  let small := divisibleRectangle l m 2 ∪ divisibleRectangle l m 3
  have hc : noncoprimeRectangle l m ⊆ small ∪ (range (l+1)).biUnion layer := by
    rintro ⟨u,v⟩ hp
    obtain ⟨hp, hcop⟩ := mem_filter.mp hp
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    obtain ⟨p, hprime, hd⟩ := Nat.exists_prime_and_dvd (show u.gcd v ≠ 1 from hcop)
    have hdu := hd.trans (Nat.gcd_dvd_left u v)
    have hdv := hd.trans (Nat.gcd_dvd_right u v)
    have hmem : (u,v) ∈ divisibleRectangle l m p := mem_filter.mpr
      ⟨mem_product.mpr ⟨hu,hv⟩, hdu, hdv⟩
    obtain ⟨hu₁,hu₂⟩ := mem_Icc.mp hu
    rcases prime_sieve_cases hprime with rfl | rfl | ⟨k,hkp,hk | hk⟩
    · exact mem_union_left _ (mem_union_left _ hmem)
    · exact mem_union_left _ (mem_union_right _ hmem)
    all_goals
      have hkm : k < l+1 := by have := Nat.le_of_dvd hu₁ hdu; omega
      apply mem_union_right
      refine mem_biUnion.mpr ⟨k, mem_range.mpr hkm, ?_⟩
      rw [hk] at hmem
      first | exact mem_union_left _ hmem | exact mem_union_right _ hmem
  have hnat : (noncoprimeRectangle l m).card ≤
      (divisibleRectangle l m 2).card + (divisibleRectangle l m 3).card +
      ∑ k ∈ range (l+1), ((divisibleRectangle l m (6*k+5)).card + (divisibleRectangle l m (6*k+7)).card) := by
    refine (card_le_card hc).trans ((card_union_le _ _).trans ?_)
    apply Nat.add_le_add (card_union_le _ _)
    refine (card_biUnion_le).trans (sum_le_sum ?_)
    intro k _
    exact card_union_le _ _
  have hreal :
      ((noncoprimeRectangle l m).card : ℝ) ≤
      ((divisibleRectangle l m 2).card : ℝ) + ((divisibleRectangle l m 3).card : ℝ) +
      ∑ k ∈ range (l+1), (((divisibleRectangle l m (6*k+5)).card : ℝ) +
        ((divisibleRectangle l m (6*k+7)).card : ℝ)) := by
    have hcast := (Nat.cast_le (α := ℝ)).mpr hnat
    push_cast at hcast
    exact hcast
  have hsum := calc
    (∑ k ∈ range (l+1), (((divisibleRectangle l m (6*k+5)).card : ℝ) +
        ((divisibleRectangle l m (6*k+7)).card : ℝ)))
        ≤ ∑ k ∈ range (l+1), ((l : ℝ)*(m : ℝ)) * (1/(6*(k : ℝ)+5)^2 + 1/(6*(k : ℝ)+7)^2) := by
          apply sum_le_sum
          intro k _
          rw [mul_add]
          exact add_le_add (by simpa using cast_divisibleRectangle_card_le l m (6*k+5) (by omega))
            (by simpa using cast_divisibleRectangle_card_le l m (6*k+7) (by omega))
    _ ≤ ((l : ℝ)*(m : ℝ)) * (1/10) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (inverse_square_sieve_tail l) (by positivity)
  have h₂ := cast_divisibleRectangle_card_le l m 2 (by decide)
  have h₃ := cast_divisibleRectangle_card_le l m 3 (by decide)
  norm_num at h₂ h₃
  linarith

def noncoprimeSquare (m : ℕ) : Finset (ℕ × ℕ) := noncoprimeRectangle m m

theorem noncoprimeSquare_bound (m : ℕ) :
    ((noncoprimeSquare m).card : ℝ) ≤ (83/180 : ℝ)*(m : ℝ)^2 := by
  simpa [noncoprimeSquare, sq] using noncoprimeRectangle_bound m m

def totientSum (m : ℕ) : ℕ := ∑ j ∈ range m, (j + 1).totient

theorem totientSum_small {m : ℕ} (hlo : 2 ≤ m) (hhi : m ≤ 25) :
    m^2 + 2*m ≤ 4 * totientSum m := by
  interval_cases m <;> decide

private def coprimeSquare (m : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 m ×ˢ Icc 1 m).filter fun p => p.1.Coprime p.2

private theorem coprimeSquare_succ_card (m : ℕ) (hm : 1 ≤ m) :
    (coprimeSquare (m+1)).card = (coprimeSquare m).card + 2*(m+1).totient := by
  let B := Icc 1 m
  let S := B.filter (m+1).Coprime
  let R := S ×ˢ {m+1}
  let C := {m+1} ×ˢ S
  have hB : Icc 1 (m+1) = insert (m+1) B := by
    ext x
    simp only [B, mem_Icc, mem_insert]
    omega
  have hmax : m+1 ∉ B := by simp [B]
  have hdiag : ¬ (m+1).Coprime (m+1) := by
    intro h
    have he : m+1 = 1 := by simpa [Nat.Coprime] using h
    omega
  have hsplit : coprimeSquare (m+1) = (coprimeSquare m ∪ R) ∪ C := by
    ext x
    rcases x with ⟨a,b⟩
    simp only [coprimeSquare, hB, R, C, S, mem_filter, mem_product, mem_insert,
      mem_union, mem_singleton, Prod.fst, Prod.snd]
    constructor
    · rintro ⟨⟨rfl | ha, rfl | hb⟩, hc⟩
      · exact (hdiag hc).elim
      · exact Or.inr ⟨rfl,hb,hc⟩
      · exact Or.inl (Or.inr ⟨⟨ha,hc.symm⟩,rfl⟩)
      · exact Or.inl (Or.inl ⟨⟨ha,hb⟩,hc⟩)
    · rintro ((⟨⟨ha,hb⟩,hc⟩ | ⟨⟨ha,hc⟩,rfl⟩) | ⟨rfl,hb,hc⟩)
      · exact ⟨⟨Or.inr ha,Or.inr hb⟩,hc⟩
      · exact ⟨⟨Or.inr ha,Or.inl rfl⟩,hc.symm⟩
      · exact ⟨⟨Or.inl rfl,Or.inr hb⟩,hc⟩
  have hdR : Disjoint (coprimeSquare m) R := by
    rw [disjoint_left]
    rintro ⟨a,b⟩ ha hb
    have hbB : b ∈ B := (mem_product.mp (mem_filter.mp ha).1).2
    have he := mem_singleton.mp (mem_product.mp hb).2
    exact hmax (he ▸ hbB)
  have hdC : Disjoint (coprimeSquare m ∪ R) C := by
    rw [disjoint_left]
    rintro ⟨a,b⟩ ha hb
    have haB : a ∈ B := by
      rcases mem_union.mp ha with ha | ha
      · exact (mem_product.mp (mem_filter.mp ha).1).1
      · exact (mem_filter.mp (mem_product.mp ha).1).1
    have he := mem_singleton.mp (mem_product.mp hb).1
    exact hmax (he ▸ haB)
  have hS : S.card = (m+1).totient := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext a
    simp only [S, B, mem_filter, mem_Icc, mem_range]
    constructor
    · rintro ⟨⟨_, ha⟩, hc⟩
      exact ⟨by omega,hc⟩
    · rintro ⟨ha,hc⟩
      have hpos : 1 ≤ a := by
        by_contra! hh
        have he : a = 0 := by omega
        subst a
        have he' : m+1 = 1 := by simpa [Nat.Coprime] using hc
        omega
      exact ⟨⟨hpos, by omega⟩,hc⟩
  rw [hsplit, card_union_of_disjoint hdC, card_union_of_disjoint hdR]
  simp [R, C, hS, two_mul, Nat.add_assoc]

private theorem coprimeSquare_card (m : ℕ) (hm : 1 ≤ m) :
    (coprimeSquare m).card + 1 = 2 * totientSum m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hz : m = 0
    · subst m
      decide
    · obtain hprev := ih (by omega)
      rw [coprimeSquare_succ_card m (by omega), totientSum, sum_range_succ]
      change (coprimeSquare m).card + 2*(m+1).totient + 1 =
        2*(totientSum m + (m+1).totient)
      omega

theorem noncoprimeSquare_card_add_totientSum (m : ℕ) (hm : 1 ≤ m) :
    (noncoprimeSquare m).card + 2*totientSum m = m^2+1 := by
  have hp := coprimeSquare_card m hm
  have hcard : (coprimeSquare m).card + (noncoprimeSquare m).card = m^2 := by
    unfold coprimeSquare noncoprimeSquare noncoprimeRectangle
    rw [← card_union_of_disjoint (disjoint_filter_filter_neg _ _ _), filter_union_filter_neg_eq]
    simp [card_product, sq]
  omega

theorem totientSum_quadratic {m : ℕ} (hm : 1 ≤ m) :
    (97/360 : ℝ)*(m : ℝ)^2 + 1/2 ≤ (totientSum m : ℝ) := by
  have hid := noncoprimeSquare_card_add_totientSum m hm
  have hid' : ((noncoprimeSquare m).card : ℝ) + 2*(totientSum m : ℝ) =
      (m : ℝ)^2+1 := by exact_mod_cast hid
  linarith [noncoprimeSquare_bound m]

theorem totientSum_bound {m : ℕ} (hm : 2 ≤ m) : m^2 + 2*m ≤ 4*totientSum m := by
  by_cases h : m ≤ 25
  · exact totientSum_small hm h
  have h26 : (26 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 26 ≤ m by omega)
  have hid := noncoprimeSquare_card_add_totientSum m (by omega)
  have hid' : ((noncoprimeSquare m).card : ℝ) + 2*(totientSum m : ℝ) =
      (m : ℝ)^2+1 := by exact_mod_cast hid
  have hs := noncoprimeSquare_bound m
  have hc : (83/180 : ℝ)*(m : ℝ)^2 ≤ (m : ℝ)^2/2 - (m : ℝ)+1 := by
    nlinarith [sq_nonneg ((m : ℝ)-26)]
  have hg : (m : ℝ)^2+2*(m : ℝ) ≤ 4*(totientSum m : ℝ) := by linarith
  exact_mod_cast hg

#print axioms totientSum_bound
#print axioms totientSum_quadratic
#print axioms noncoprimeRectangle_bound

#print axioms inverse_square_sieve_tail
#print axioms noncoprimeSquare_bound

end Erdos272.Nonstarred
