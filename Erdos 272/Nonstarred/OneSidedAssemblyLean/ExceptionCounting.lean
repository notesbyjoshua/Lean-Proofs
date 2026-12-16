import Nonstarred.OneSidedAssemblyLean.ExceptionShapes

namespace Erdos272.Nonstarred

open Finset

private def signedDirections : Finset Bool := univ

def divisibleSlotsAt (n c k : ℕ) (side : Bool) : Finset (Finset ℕ) :=
  (signedDirections ×ˢ Icc 1 (sideLength n c side/k)).image
    (fun p => {signedPoint c p.1 p.2,signedPoint c side (p.2*k)})

def divisibleExceptionSlots (n c : ℕ) : Finset (Finset ℕ) :=
  (Icc 2 n).biUnion fun k => signedDirections.biUnion (divisibleSlotsAt n c k)

def primeSteps (t : ℕ) : Finset ℕ := (Icc 1 t).filter Nat.Prime

def primeIndexPairs (t : ℕ) : Finset (ℕ × ℕ) :=
  (primeSteps t ×ˢ primeSteps t).filter fun p => p.1 < p.2

def primeSlotsAt (n c : ℕ) (p : ℕ × ℕ) (side : Bool) : Finset (Finset ℕ) :=
  (Icc 1 (sideLength n c side/(p.1*p.2))).image
    (fun g => {signedPoint c side (g*p.1),signedPoint c side (g*p.2)})

def primeExceptionSlots (n c t : ℕ) : Finset (Finset ℕ) :=
  (primeIndexPairs t).biUnion fun p => signedDirections.biUnion (primeSlotsAt n c p)

def exceptionSlots (n c t : ℕ) : Finset (Finset ℕ) :=
  divisibleExceptionSlots n c ∪ primeExceptionSlots n c t

theorem exceptional_shape_mem_slots {n c t : ℕ} {T : Finset ℕ}
    (hc : c ∈ Icc 1 n) (h : ExceptionalPairShape n c t T) : T ∈ exceptionSlots n c t := by
  rcases h with h | h
  · obtain ⟨l,r,j,k,hj,hk,hbd,rfl⟩ := h
    have hlim : sideLength n c r ≤ n := by
      have hcn := (mem_Icc.mp hc).2
      cases r <;> simp [sideLength] <;> omega
    have hkn : k ≤ n := (Nat.le_of_dvd (Nat.mul_pos hj (by omega)) (dvd_mul_left k j)).trans (hbd.trans hlim)
    exact mem_union_left _ (mem_biUnion.mpr ⟨k,mem_Icc.mpr ⟨hk,hkn⟩,
      mem_biUnion.mpr ⟨r,mem_univ _,mem_image.mpr
        ⟨(l,j),mem_product.mpr ⟨mem_univ _,mem_Icc.mpr
          ⟨hj,(Nat.le_div_iff_mul_le (by omega)).mpr hbd⟩⟩,rfl⟩⟩⟩)
  · obtain ⟨side,g,p,q,hg,hp,hq,hpq,hqt,hbd,rfl⟩ := h
    have hp' : p ∈ primeSteps t := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,hpq.le.trans hqt⟩,hp⟩
    have hq' : q ∈ primeSteps t := mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.pos,hqt⟩,hq⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨(p,q),mem_filter.mpr
      ⟨mem_product.mpr ⟨hp',hq'⟩,hpq⟩,mem_biUnion.mpr ⟨side,mem_univ _,mem_image.mpr
        ⟨g,mem_Icc.mpr ⟨hg,(Nat.le_div_iff_mul_le (Nat.mul_pos hp.pos hq.pos)).mpr
          (by simpa only [← Nat.mul_assoc] using hbd)⟩,rfl⟩⟩⟩)

private theorem side_length_sum {n c : ℕ} (hc : c ∈ Icc 1 n) :
    (∑ side ∈ signedDirections, (sideLength n c side : ℝ)) ≤ n := by
  have he : (signedDirections : Finset Bool) = {false,true} := by decide
  rw [he,sum_pair (by decide)]
  obtain ⟨hc₁,hcn⟩ := mem_Icc.mp hc
  simp only [sideLength,Bool.false_eq_true,if_false,if_true,Nat.cast_sub hc₁,Nat.cast_sub hcn,Nat.cast_one]
  linarith

private theorem cast_div_le {j k : ℕ} (hk : 0 < k) :
    ((j/k : ℕ) : ℝ) ≤ (j : ℝ)/k := by
  apply (le_div_iff₀ (by exact_mod_cast hk)).mpr
  exact_mod_cast Nat.div_mul_le_self j k

theorem divisible_exception_slots_bound {n c : ℕ} (hc : c ∈ Icc 1 n) :
    ((divisibleExceptionSlots n c).card : ℝ) ≤
      2*(n : ℝ)*(harmonic n-1 : ℚ) := by
  classical
  let K := Icc 2 n
  have hs : ((divisibleExceptionSlots n c).card : ℝ) ≤
      ∑ k ∈ K, ∑ side ∈ signedDirections, ((divisibleSlotsAt n c k side).card : ℝ) := by
    have h₁ : ((divisibleExceptionSlots n c).card : ℝ) ≤
        ∑ k ∈ K, ((signedDirections.biUnion (divisibleSlotsAt n c k)).card : ℝ) := by
      exact_mod_cast (show (divisibleExceptionSlots n c).card ≤ _ from card_biUnion_le)
    exact h₁.trans (sum_le_sum (fun k _ => by
      exact_mod_cast (show (signedDirections.biUnion (divisibleSlotsAt n c k)).card ≤ _ from card_biUnion_le)))
  have hterm : ∀ k ∈ K, (∑ side ∈ signedDirections, ((divisibleSlotsAt n c k side).card : ℝ)) ≤
      2*(n : ℝ)/k := by
    intro k hk
    have hk₀ : 0 < k := by have := (mem_Icc.mp hk).1; omega
    have hside : ∀ side ∈ signedDirections, ((divisibleSlotsAt n c k side).card : ℝ) ≤
        2*((sideLength n c side : ℝ)/k) := by
      intro side _
      have h := (card_image_le (s := signedDirections ×ˢ Icc 1 (sideLength n c side/k))
        (f := fun p => ({signedPoint c p.1 p.2,signedPoint c side (p.2*k)} : Finset ℕ)))
      rw [card_product,Nat.card_Icc,Nat.add_sub_cancel] at h
      have hsCard : signedDirections.card = 2 := by decide
      rw [hsCard] at h
      exact (by exact_mod_cast h : ((divisibleSlotsAt n c k side).card : ℝ) ≤
        2*((sideLength n c side/k : ℕ) : ℝ)).trans
          (mul_le_mul_of_nonneg_left (cast_div_le hk₀) (by norm_num))
    have h := sum_le_sum hside
    rw [← mul_sum,← sum_div] at h
    have hh := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (side_length_sum hc) (show 0 ≤ (k : ℝ) by positivity))
      (show 0 ≤ (2 : ℝ) by norm_num)
    exact h.trans (hh.trans_eq (by ring))
  have h := hs.trans (sum_le_sum hterm)
  have he : ∀ k : ℕ, (2 : ℝ)*n/k = 2*n*(1/(k : ℝ)) := by intro k; ring
  simp only [he,← mul_sum] at h
  have hi : Icc 1 n = insert 1 K := by
    have hn := (mem_Icc.mp hc).1.trans (mem_Icc.mp hc).2
    ext x
    simp only [mem_Icc,K,mem_insert]
    omega
  have hH : (harmonic n : ℝ) = 1+∑ k ∈ K, (1 : ℝ)/(k : ℝ) := by
    simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,hi]
    rw [sum_insert (by simp [K])]
    simp [one_div]
  push_cast
  have he' : (∑ k ∈ K, (1 : ℝ)/(k : ℝ)) = (harmonic n : ℝ)-1 := by linarith only [hH]
  rwa [he'] at h

theorem prime_exception_slots_bound {n c t : ℕ} (hc : c ∈ Icc 1 n) :
    ((primeExceptionSlots n c t).card : ℝ) ≤
      ((n : ℝ)/2)*(∑ p ∈ primeSteps t, (1 : ℝ)/(p : ℝ))^2 := by
  classical
  let K := primeIndexPairs t
  let R := primeSteps t
  let w := fun p : ℕ × ℕ => (1 : ℝ)/((p.1 : ℝ)*p.2)
  have hs : ((primeExceptionSlots n c t).card : ℝ) ≤
      ∑ p ∈ K, ∑ side ∈ signedDirections, ((primeSlotsAt n c p side).card : ℝ) := by
    have h₁ : ((primeExceptionSlots n c t).card : ℝ) ≤
        ∑ p ∈ K, ((signedDirections.biUnion (primeSlotsAt n c p)).card : ℝ) := by
      exact_mod_cast (show (primeExceptionSlots n c t).card ≤ _ from card_biUnion_le)
    exact h₁.trans (sum_le_sum (fun p _ => by
      exact_mod_cast (show (signedDirections.biUnion (primeSlotsAt n c p)).card ≤ _ from card_biUnion_le)))
  have hterm : ∀ p ∈ K, (∑ side ∈ signedDirections, ((primeSlotsAt n c p side).card : ℝ)) ≤
      (n : ℝ)*w p := by
    intro p hp
    obtain ⟨hp₁,hp₂⟩ := mem_product.mp (mem_filter.mp hp).1
    have hd : 0 < p.1*p.2 := Nat.mul_pos (mem_filter.mp hp₁).2.pos (mem_filter.mp hp₂).2.pos
    have hsum : (∑ side ∈ signedDirections, ((primeSlotsAt n c p side).card : ℝ)) ≤
        ∑ side ∈ signedDirections, (sideLength n c side : ℝ)/(p.1*p.2 : ℕ) := by
      apply sum_le_sum
      intro side _
      have h := card_image_le (s := Icc 1 (sideLength n c side/(p.1*p.2)))
        (f := fun g => ({signedPoint c side (g*p.1),signedPoint c side (g*p.2)} : Finset ℕ))
      rw [Nat.card_Icc,Nat.add_sub_cancel] at h
      exact (by exact_mod_cast h : ((primeSlotsAt n c p side).card : ℝ) ≤
        ((sideLength n c side/(p.1*p.2) : ℕ) : ℝ)).trans (cast_div_le hd)
    rw [← sum_div] at hsum
    exact hsum.trans ((div_le_div_of_nonneg_right (side_length_sum hc) (by positivity)).trans_eq
      (by dsimp [w]; push_cast; ring))
  have h := hs.trans (sum_le_sum hterm)
  rw [← mul_sum] at h
  let S := K.map (Equiv.prodComm ℕ ℕ).toEmbedding
  have hS (p : ℕ × ℕ) (hp : p ∈ S) : p ∈ R ×ˢ R ∧ p.2 < p.1 := by
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
    obtain ⟨hmem,hq'⟩ := mem_filter.mp hq
    obtain ⟨h₁,h₂⟩ := mem_product.mp hmem
    exact ⟨mem_product.mpr ⟨h₂,h₁⟩,hq'⟩
  have hdis : Disjoint K S := by
    rw [disjoint_left]
    intro p hp hS'
    exact (not_lt_of_ge (hS p hS').2.le) (mem_filter.mp hp).2
  have hcov : K ∪ S ⊆ R ×ˢ R :=
    union_subset (fun _ hp => (mem_filter.mp hp).1) (fun p hp => (hS p hp).1)
  have hswap : (∑ p ∈ S, w p) = ∑ p ∈ K, w p := by
    rw [sum_map]
    apply sum_congr rfl
    intro p _
    dsimp [w]
    rw [mul_comm]
  have hh : (∑ p ∈ K ∪ S, w p) ≤ ∑ p ∈ R ×ˢ R, w p :=
    sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by dsimp [w]; positivity)
  rw [sum_union hdis,hswap] at hh
  have hr : (∑ p ∈ R ×ˢ R, w p) = (∑ p ∈ R, (1 : ℝ)/(p : ℝ))^2 := by
    have he (p : ℕ × ℕ) : w p = (1/(p.1 : ℝ))*(1/(p.2 : ℝ)) := by dsimp [w]; ring
    simp only [he,sum_product,← mul_sum,← sum_mul,sq]
  rw [hr] at hh
  have hscaled := mul_le_mul_of_nonneg_left hh (show 0 ≤ (n : ℝ)/2 by positivity)
  dsimp [R] at hscaled
  nlinarith only [h,hscaled]

#print axioms divisible_exception_slots_bound
#print axioms prime_exception_slots_bound

end Erdos272.Nonstarred
