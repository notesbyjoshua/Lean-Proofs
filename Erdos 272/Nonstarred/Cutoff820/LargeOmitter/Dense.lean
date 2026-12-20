import Nonstarred.Cutoff820.LargeOmitter.Cover
import Nonstarred.Cutoff820.CoreThreshold.Weighted

namespace Erdos272.Nonstarred.Cutoff820
open Finset

theorem many_short_ratio {n c : ℕ} (hn : 820 ≤ n) {F T P Y : Finset (Finset ℕ)}
    (hc : c ∈ Icc 1 n) (hF : Admissible n F)
    (ht : n-1 < P.card + T.card)
    (hP : ∀ A ∈ P, A ∈ F ∧ c ∈ A ∧ A.card = 2)
    (hT : ∀ A ∈ T, A ∈ F ∧ c ∈ A ∧ A.card = 3)
    (hY : Y ⊆ crookedMembers F) (ha : ∀ D ∈ Y, c ∉ D) :
    100000*(P.card + Y.card) ≤ 511*(n-1)^2 := by
  by_cases h0 : n ≤ 900
  · have hy := many_short_cost (cost := 6*(n+310)) (by omega) hc hF ht hP hT hY ha
      (fun h' => strict_pair_cost h0 hF h') (by omega)
    have hmul := Nat.mul_le_mul_right (n-1) (show 819 ≤ n-1 by omega)
    rw [sq]
    omega
  by_cases h : n ≤ 1080
  · have hy := many_short_cost (cost := 6*(n+374)) (by omega) hc hF ht hP hT hY ha
      (fun h' => wide_pair_cost h hF h') (by omega)
    have hmul := Nat.mul_le_mul_right (n-1) (show 900 ≤ n-1 by omega)
    rw [sq]
    omega
  have hy := many_short_uniform hn hc hF ht hP hT hY ha
  have hmul := Nat.mul_le_mul_right (n-1) (show 1080 ≤ n-1 by omega)
  rw [sq]
  omega

private theorem dense_budget {n b : ℕ} (hn : 820 ≤ n) (hb : 1000*b ≤ 60*n) :
    5670*b*n+1000*(33*n+6) ≤ coreAllowance n*n := by
  have ha : 381*n ≤ coreAllowance n := by
    unfold coreAllowance
    split
    · omega
    · omega
  have hm := Nat.mul_le_mul_right n (show 820 ≤ n from hn)
  linarith only [hm,Nat.mul_le_mul_right n hb,Nat.mul_le_mul_right n ha,hn]

/-- The small end of the many-short-row case, for all orders in the conjectured range. -/
theorem dense_exclusion {n c : ℕ} {F : Finset (Finset ℕ)} {B : Finset ℕ}
    (hn : 820 ≤ n) (hF : Admissible n F) (hc : c ∈ shortCore n F 3)
    (ht : n-1 < (F.filter (fun A => A.card = 2)).card +
      (F.filter (fun A => A.card = 3)).card)
    (hb : B ∈ F) (hbc : c ∉ B) (hs : 1000*B.card ≤ 60*n) :
    F.card ≤ n.choose 2+1 := by
  have h := mem_shortCore.mp hc
  refine weighted_count_at_cost (cost := 33*n+6) (loss := 0) hn hF h.1
    (fun A ha he => h.2 A ha (by omega)) hb hbc (by omega) ?_ ?_
    (by simpa using dense_budget hn hs)
  · intro Y hy ha
    have hh := many_short_uniform hn h.1 hF ht
      (fun A hA => ⟨(mem_filter.mp hA).1,h.2 A (mem_filter.mp hA).1
        (by rw [(mem_filter.mp hA).2]; decide),(mem_filter.mp hA).2⟩)
      (fun A hA => ⟨(mem_filter.mp hA).1,h.2 A (mem_filter.mp hA).1
        (by rw [(mem_filter.mp hA).2]),(mem_filter.mp hA).2⟩) hy ha
    omega
  · intro P hP hp
    simpa using genuine_ap_stock_bound hF hP hp

#print axioms many_short_ratio
#print axioms dense_exclusion
end Erdos272.Nonstarred.Cutoff820
