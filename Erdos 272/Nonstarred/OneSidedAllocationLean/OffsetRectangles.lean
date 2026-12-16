import Nonstarred.OneSidedAllocationLean.RectangleError
import Mathlib.Data.Int.CardIntervalMod

namespace Erdos272.Nonstarred

open Finset

def offsetMagnitude (c x : ℕ) : ℕ := ((x : ℤ)-c).natAbs

theorem offset_dvd_iff_modEq {c x k : ℕ} :
    k ∣ offsetMagnitude c x ↔ x ≡ c [MOD k] := by
  rw [← Int.natCast_modEq_iff,Int.modEq_comm (a := (x : ℤ)),Int.modEq_iff_dvd,
    ← Int.dvd_natAbs,Int.natCast_dvd_natCast,offsetMagnitude]

theorem interval_offset_rounding {a b c k : ℕ} (hab : a ≤ b) (hk : 0 < k) :
    |((divisibleCoordinates (Ioc a b) (offsetMagnitude c) k).card : ℝ)-
      ((b : ℝ)-a)/k| ≤ 1 := by
  have hset : divisibleCoordinates (Ioc a b) (offsetMagnitude c) k =
      (Ioc a b).filter fun x => x ≡ c [MOD k] := by
    ext x
    simp only [divisibleCoordinates,mem_filter,offset_dvd_iff_modEq]
  rw [hset]
  let lo := ((a : ℚ)-c)/k
  let hi := ((b : ℚ)-c)/k
  have hk' : 0 < (k : ℚ) := by exact_mod_cast hk
  have hh : lo ≤ hi := div_le_div_of_nonneg_right
    (sub_le_sub_right (by exact_mod_cast hab) (c : ℚ)) hk'.le
  have he := Nat.Ioc_filter_modEq_card a b hk c
  change (_ : ℤ) = max (⌊hi⌋-⌊lo⌋) 0 at he
  rw [max_eq_left (sub_nonneg.mpr (Int.floor_mono hh))] at he
  have he' : (((Ioc a b).filter fun x => x ≡ c [MOD k]).card : ℚ) =
      (⌊hi⌋ : ℚ)-(⌊lo⌋ : ℚ) := by exact_mod_cast he
  have hiLo : hi-lo = ((b : ℚ)-a)/k := by dsimp [hi,lo]; ring
  have hq : |(((Ioc a b).filter fun x => x ≡ c [MOD k]).card : ℚ)-
      ((b : ℚ)-a)/k| ≤ 1 := by
    rw [he',← hiLo,abs_le]
    constructor <;> linarith only [Int.floor_le hi,Int.floor_le lo,Int.lt_floor_add_one hi,
      Int.lt_floor_add_one lo]
  have hreal := (Rat.cast_le (K := ℝ)).2 hq
  push_cast at hreal
  exact hreal

theorem split_interval_offset_rounding {a b u v c k : ℕ} (hab : a ≤ b) (huv : u ≤ v)
    (hdis : Disjoint (Ioc a b) (Ioc u v)) (hk : 0 < k) :
    |((divisibleCoordinates (Ioc a b ∪ Ioc u v) (offsetMagnitude c) k).card : ℝ)-
      (((b : ℝ)-a)+((v : ℝ)-u))/k| ≤ 2 := by
  rw [divisibleCoordinates,filter_union,card_union_of_disjoint (hdis.mono (filter_subset _ _) (filter_subset _ _)),
    Nat.cast_add,add_div]
  have he : ∀ x y p q : ℝ, x+y-(p+q) = (x-p)+(y-q) := by intros; ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  simpa only [divisibleCoordinates,show (1 : ℝ)+1 = 2 by norm_num] using
    add_le_add (interval_offset_rounding (c := c) hab hk) (interval_offset_rounding (c := c) huv hk)

theorem ground_offset_gcd_cutoff {n c x y d : ℕ} (hc : c ∈ Icc 1 n)
    (hx : x ∈ noncentralGround n c)
    (hd : 0 < d) (hdiv : d ∣ (offsetMagnitude c x).gcd (offsetMagnitude c y)) :
    0 < (offsetMagnitude c x).gcd (offsetMagnitude c y) ∧
      (offsetMagnitude c x).gcd (offsetMagnitude c y) ≤ d*((n-1)/d) := by
  obtain ⟨hxne,hxg⟩ := mem_erase.mp hx
  have h₀ : 0 < offsetMagnitude c x := by
    unfold offsetMagnitude
    omega
  have hle : offsetMagnitude c x ≤ n-1 := by
    unfold offsetMagnitude
    obtain ⟨hc₁,hcn⟩ := mem_Icc.mp hc
    obtain ⟨hx₁,hxn⟩ := mem_Icc.mp hxg
    omega
  have hg := Nat.le_of_dvd h₀ (Nat.gcd_dvd_left (offsetMagnitude c x) (offsetMagnitude c y))
  refine ⟨Nat.gcd_pos_of_pos_left _ h₀,?_⟩
  obtain ⟨j,hj⟩ := hdiv
  have hm : j*d ≤ n-1 := by simpa only [Nat.mul_comm j d,← hj] using hg.trans hle
  have hj' : j ≤ (n-1)/d := (Nat.le_div_iff_mul_le hd).2 hm
  rw [hj]
  exact Nat.mul_le_mul_left d hj'

theorem ordered_gcd_pairs_half (S : Finset ℕ) (c d : ℕ) :
    2*((S ×ˢ S).filter fun p => p.1 < p.2 ∧
      (offsetMagnitude c p.1).gcd (offsetMagnitude c p.2) = d).card ≤
      ((S ×ˢ S).filter fun p => (offsetMagnitude c p.1).gcd (offsetMagnitude c p.2) = d).card := by
  let Q := (S ×ˢ S).filter fun p => p.1 < p.2 ∧
    (offsetMagnitude c p.1).gcd (offsetMagnitude c p.2) = d
  let T := (S ×ˢ S).filter fun p => (offsetMagnitude c p.1).gcd (offsetMagnitude c p.2) = d
  let V := Q.map (Equiv.prodComm ℕ ℕ).toEmbedding
  have hQ : Q ⊆ T := fun _ hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.2⟩
  have hV : V ⊆ T := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
    obtain ⟨ht,_,hg⟩ := mem_filter.mp hq
    obtain ⟨h₁,h₂⟩ := mem_product.mp ht
    exact mem_filter.mpr ⟨mem_product.mpr ⟨h₂,h₁⟩,by simpa [Nat.gcd_comm] using hg⟩
  have hdis : Disjoint Q V := by
    rw [disjoint_left]
    intro p hp hp'
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hp'
    have h₁ := (mem_filter.mp hp).2.1
    have h₂ := (mem_filter.mp hq).2.1
    change q.2 < q.1 at h₁
    exact (lt_asymm h₁ h₂)
  have h := card_le_card (union_subset hQ hV)
  rw [card_union_of_disjoint hdis] at h
  change _ ≤ T.card
  simpa [V,two_mul] using h

#print axioms interval_offset_rounding
#print axioms split_interval_offset_rounding
#print axioms ordered_gcd_pairs_half

end Erdos272.Nonstarred
