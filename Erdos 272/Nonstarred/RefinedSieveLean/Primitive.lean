import Nonstarred.RefinedSieveLean.SmallPrimes

namespace Erdos272.Nonstarred

open Finset
open scoped BigOperators

def windowOrderedCoprime (l r : ℕ) : Finset (ℤ × ℤ) :=
  ((windowOffsets l r) ×ˢ (windowOffsets l r)).filter
    fun w => w.1.natAbs.Coprime w.2.natAbs

def windowPrimitivePairs (l r : ℕ) : Finset (ℤ × ℤ) :=
  (windowOrderedCoprime l r).filter fun w => w.1 < w.2

theorem window_primitive_from_ordered (l r : ℕ) :
    (windowOrderedCoprime l r).card ≤ 2*(windowPrimitivePairs l r).card+2 := by
  let C := windowOrderedCoprime l r
  let W := windowPrimitivePairs l r
  let D := C.filter fun w => w.1 = w.2
  let E := W.image Prod.swap
  have hD : D ⊆ ({(-1,-1),(1,1)} : Finset (ℤ × ℤ)) := by
    rintro ⟨x,y⟩ hw
    obtain ⟨hc,hxy⟩ := mem_filter.mp hw
    obtain ⟨_,hcop⟩ := mem_filter.mp hc
    change x = y at hxy
    subst y
    change x.natAbs.gcd x.natAbs = 1 at hcop
    rw [Nat.gcd_self] at hcop
    have hx : x = -1 ∨ x = 1 := by omega
    rcases hx with hx | hx <;> simp [hx]
  have hC : C ⊆ W∪E∪D := by
    rintro ⟨x,y⟩ hxy
    rcases lt_trichotomy x y with h | h | h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hxy,h⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hxy,h⟩)
    · obtain ⟨hw,hco⟩ := mem_filter.mp hxy
      obtain ⟨hx,hy⟩ := mem_product.mp hw
      have hyx : (y,x) ∈ C :=
        mem_filter.mpr ⟨mem_product.mpr ⟨hy,hx⟩,hco.symm⟩
      exact mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨(y,x),mem_filter.mpr ⟨hyx,h⟩,rfl⟩))
  have h₁ := (card_le_card hC).trans (card_union_le (W∪E) D)
  have h₂ := card_union_le W E
  have h₃ : E.card ≤ W.card := card_image_le
  have h₄ : D.card ≤ 2 := (card_le_card hD).trans (by decide)
  change C.card ≤ 2*W.card+2
  omega

def windowLargePrimes (l r : ℕ) : Finset ℕ :=
  (Icc 48 (max l r)).filter Nat.Prime

private def commonDivisorPairs (l r p : ℕ) : Finset (ℤ × ℤ) :=
  windowMultiples l r p ×ˢ windowMultiples l r p

theorem window_ordered_from_small_primes {l r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ≤ 47, Nat.Prime p → p ∈ P) :
    let T : ℝ := ((l+r : ℕ) : ℝ)
    ((smallPrimePairs l r P).card : ℝ) - (4251/1000000 : ℝ)*T^2 ≤
      ((windowOrderedCoprime l r).card : ℝ) := by
  dsimp only
  let T : ℝ := ((l+r : ℕ) : ℝ)
  let Q := windowLargePrimes l r
  let C := windowOrderedCoprime l r
  let S := smallPrimePairs l r P
  let D := Q.biUnion (commonDivisorPairs l r)
  have hcover : S ⊆ C∪D := by
    intro w hw
    obtain ⟨hbox,hS⟩ := mem_filter.mp hw
    change ∀ p ∈ P, ¬ (p ∣ w.1.natAbs ∧ p ∣ w.2.natAbs) at hS
    by_cases h : w.1.natAbs.Coprime w.2.natAbs
    · exact mem_union_left _ (mem_filter.mpr ⟨hbox,h⟩)
    · obtain ⟨p,hp,hx,hy⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      have hp' : 48 ≤ p := by
        by_contra! hlt
        exact hS p (hP p (by omega) hp) ⟨hx,hy⟩
      obtain ⟨hw₁,hw₂⟩ := mem_product.mp hbox
      have ⟨hnz,hl,hr⟩ := show w.1 ≠ 0 ∧ -(l : ℤ) ≤ w.1 ∧ w.1 ≤ (r : ℤ) by
        simpa [windowOffsets] using hw₁
      have hpmax : p ≤ max l r := (Nat.le_of_dvd (by omega) hx).trans (by omega)
      have hpQ : p ∈ Q := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp',hpmax⟩,hp⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨p,hpQ,
        mem_product.mpr ⟨mem_filter.mpr ⟨hw₁,hx⟩,mem_filter.mpr ⟨hw₂,hy⟩⟩⟩)
  have hcard : (S.card : ℝ) ≤ (C.card : ℝ)+∑ p ∈ Q, ((commonDivisorPairs l r p).card : ℝ) := by
    have hD : D.card ≤ ∑ p ∈ Q, (commonDivisorPairs l r p).card := card_biUnion_le
    have h := ((card_le_card hcover).trans (card_union_le C D)).trans (Nat.add_le_add_left hD _)
    exact_mod_cast h
  have hsum : (∑ p ∈ Q, ((commonDivisorPairs l r p).card : ℝ)) ≤
      ∑ p ∈ Q, T^2*(1/(p : ℝ)^2) := by
    apply sum_le_sum
    intro p hp
    have hpos := (mem_filter.mp hp).2.pos
    have hround := (window_multiples_rounding (l := l) (r := r) hpos).1
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ ((windowMultiples l r p).card : ℝ)) hround 2
    rw [commonDivisorPairs,card_product,Nat.cast_mul,← pow_two]
    convert hs using 1
    dsimp [T]
    ring
  rw [← mul_sum] at hsum
  have hp := refined_sieve_prime_tail (S := Q) (fun p hp => by
    obtain ⟨hi,hprime⟩ := mem_filter.mp hp
    exact ⟨(mem_Icc.mp hi).1,hprime⟩)
  have hlarge := mul_le_mul_of_nonneg_left hp.le (sq_nonneg T)
  change (S.card : ℝ)-(4251/1000000 : ℝ)*T^2 ≤ (C.card : ℝ)
  linarith only [hcard,hsum,hlarge]

#print axioms window_ordered_from_small_primes
#print axioms window_primitive_from_ordered

end Erdos272.Nonstarred
