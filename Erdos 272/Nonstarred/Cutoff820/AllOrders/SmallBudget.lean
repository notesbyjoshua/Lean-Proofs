import Nonstarred.Cutoff820.AllOrders.SmallStock
import Nonstarred.Cutoff820.AllOrders.DenseStock
import Nonstarred.Cutoff820.AllOrders.Branches

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset DenseChecks SmallChecks
open scoped Classical
variable {n s r c : ℕ} {F : Finset (Finset ℕ)}

theorem small_ratio (hn : 820 ≤ n) (hs : 400*s^2 < 729*n) :
    1000*s ≤ (n+820)*24 := by
  by_contra! he
  have h := Nat.pow_le_pow_left he.le 2
  have hc : (400:ℤ)*s^2 < 729*n := by exact_mod_cast hs
  have hh : (((n:ℤ)+820)*24)^2 ≤ (1000*(s:ℤ))^2 := by exact_mod_cast h
  have h₀ : (820:ℤ) ≤ n := by exact_mod_cast hn
  nlinarith only [hh,hc,sq_nonneg ((n:ℤ)-820),h₀]

theorem small_scalar (hn : 820 ≤ n) (hr : r ≤ s) (hs : 400*s^2 < 729*n)
    (hcase : r < 24 ∨ 1200 ≤ n) :
    genuineStock n + (s + max 24 r + 2)*n ≤ n.choose 2 := by
  have h₀ : 1000*s ≤ 48*n := by have := small_ratio hn hs; omega
  have h₁ : 1000*(s+max 24 r+2) ≤ 80*n := by
    rcases hcase with h|h
    · omega
    have hh : 1000*s ≤ 39*n := by
      by_contra! he
      have h₂ := Nat.pow_le_pow_left he.le 2
      nlinarith only [h₂,hs,Nat.mul_le_mul_right n h]
    omega
  have hstock := sharp_stock_bound hn
  have hbase : Real.log (410 : ℝ) ≤ 13/2 := by
    have h : (410 : ℚ) ≤ ∑ i ∈ range 17, (13/2 : ℚ)^i/i.factorial := by decide +kernel
    have hr := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at hr
    have he := hr.trans (Real.sum_le_exp_of_nonneg (x := 13/2) (by norm_num) 17)
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 410),Real.exp_le_exp] at he
    exact he
  have hnR : (820 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hlog : Real.log ((n : ℝ)/2) ≤ 11/2+(n : ℝ)/820 := by
    rw [show (n : ℝ)/2 = 410*((n : ℝ)/820) by ring,
      Real.log_mul (by norm_num) (ne_of_gt (by positivity))]
    linarith only [hbase,Real.log_le_sub_one_of_pos (show 0 < (n : ℝ)/820 by positivity)]
  have hl := mul_le_mul_of_nonneg_left hlog hn0.le

  have hb : 1000*(↑(s+max 24 r+2 : ℕ):ℝ) ≤ 80*n := by exact_mod_cast h₁
  have hle : (genuineStock n : ℝ) + ↑(s+max 24 r+2 : ℕ)*n ≤ (n:ℝ)*((n:ℝ)-1)/2 := by
    nlinarith only [hstock,hl,hnR,mul_le_mul_of_nonneg_left hnR hn0.le,
      mul_le_mul_of_nonneg_right hb hn0.le]
  rw [Nat.choose_two_right]
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  have hcast : (↑(n-1 : ℕ) : ℝ) = (n : ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
  rw [← hcast] at hle
  exact_mod_cast (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mp hle

theorem small_budget (hn : 820 ≤ n) (hF : Admissible n F)
    (hr : r ≤ s) (hs : 400*s^2 < 729*n)
    (hfirst : ∀ j < r, 1 < (shortCore n F j).card)
    (hfew : (shortRows F).card ≤ n-1)
    (hC : (crookedMembers F).card ≤ (s + max 24 r + 1)*n) :
    F.card ≤ n.choose 2 + 1 := by
  let G := F.filter (fun A => 3 ≤ A.card ∧ NonemptyAP A)
  have hsub : F ⊆ G ∪ crookedMembers F ∪ shortRows F := by
    intro A ha
    by_cases h : A.card ≤ 3
    · exact mem_union_right _ (mem_filter.mpr ⟨ha,h⟩)
    apply mem_union_left
    by_cases hp : NonemptyAP A
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,by omega,hp⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨ha,hp⟩)
  have hle := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le G _) _))
  have he : (s+max 24 r+2)*n = (s+max 24 r+1)*n+n := by ring
  by_cases hcase : r < 24 ∨ 1200 ≤ n
  · have hg : G.card ≤ genuineStock n :=
      genuine_ap_stock_bound hF (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
    have := small_scalar hn hr hs hcase
    omega
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp (hfirst 23 (by omega))
  have hg : G.card ≤ addUp (cap24 n) ((n-1)/23) + 2024 := by
    have h (x y) (hx : x ∈ shortCore n F 23) (hy : y ∈ shortCore n F 23) (hxy : x < y) :=
      common24 (by omega : 1 ≤ n) hF (S := G) (filter_subset _ _)
        (fun _ ha => (mem_filter.mp ha).2.2) hxy
        (fun A ha hl => ⟨(mem_shortCore.mp hx).2 A ha (by omega),
          (mem_shortCore.mp hy).2 A ha (by omega)⟩)
    rcases lt_or_gt_of_ne huv with h'|h'
    · exact h u v hu hv h'
    · exact h v u hv hu h'
  have ht := checked n hn (by omega)
  unfold test24 at ht
  have hsm := small_ratio hn hs
  have hi := Nat.mul_le_mul_right n (show s + max 24 r + 2 ≤ 2*((n+820)*24/1000)+2 by omega)
  rw [Nat.choose_two_right]
  omega

#print axioms small_scalar
#print axioms small_budget
end Erdos272.Nonstarred.Cutoff820.AllOrders
