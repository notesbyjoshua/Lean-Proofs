import Nonstarred.OneSidedAssemblyLean.CenterSizeBand
import Nonstarred.OneSidedAssemblyLean.CappedHarmonic

namespace Erdos272.Nonstarred

open Finset

theorem shallow_size_band_log_bound {n s t h : ℕ} {F : Finset (Finset ℕ)}
    (hn : 0 < n) (hF : Admissible n F) (hs : 3*h+2 ≤ s) (hst : s ≤ t) :
    let L := ((s-2*h : ℕ) : ℝ)
    ((shallowSizeBand F s t h).card : ℝ) ≤
      (n : ℝ)^2/L*(3+Real.log 4+2*Real.log (t/L))+(h+2 : ℝ)*n^2/L^2 := by
  dsimp only
  let L := s-2*h
  let N : ℝ := n
  let M : ℝ := N/L
  let K := Icc 1 (n/L)
  have hL₀ : 0 < L := by dsimp [L]; omega
  have hL : 0 < (L : ℝ) := by exact_mod_cast hL₀
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast hn
  have hM : 0 < M := div_pos hN hL
  have hLt : (L : ℝ) ≤ t := by exact_mod_cast (show L ≤ t by dsimp [L]; omega)
  have ht : 0 < (t : ℝ) := hL.trans_le hLt
  have hm : ((n/L : ℕ) : ℝ) ≤ M := by
    apply (le_div_iff₀ hL).mpr
    dsimp [N]
    exact_mod_cast Nat.div_mul_le_self n L
  have h₄ : (∑ d ∈ K, min (4*N) ((N*M)/(d : ℝ))) ≤ N*M*(1+Real.log 4) := by
    have hcut : N*M/(4*N) ≤ M := by
      apply (div_le_iff₀ (by positivity : 0 < 4*N)).mpr
      nlinarith only [mul_pos hN hM]
    have h := capped_harmonic_sum (C := 4*N) (M := N*M) (X := M) (by positivity)
      (by positivity) hm hcut
    have he : M*(4*N)/(N*M) = 4 := by field_simp <;> ring
    rwa [he] at h
  have hcap : (∑ d ∈ K, min (t : ℝ) (N/d)) ≤ N*(1+Real.log (t/L)) := by
    have hcut : N/(t : ℝ) ≤ M := div_le_div_of_nonneg_left hN.le hL hLt
    have h := capped_harmonic_sum ht hN hm hcut
    have he : M*t/N = (t : ℝ)/L := by dsimp [M]; field_simp <;> ring
    rwa [he] at h
  have hplus : (∑ d ∈ K, min (t : ℝ) (N/d+1)) ≤ N*(1+Real.log (t/L))+M := by
    have hpoint (d : ℕ) (_ : d ∈ K) :
        min (t : ℝ) (N/d+1) ≤ min (t : ℝ) (N/d)+1 := by
      rcases le_total (t : ℝ) (N/d) with hh | hh
      · rw [min_eq_left hh]
        have := min_le_left (t : ℝ) (N/d+1)
        linarith
      · rw [min_eq_right hh]
        exact min_le_right _ _
    have h := sum_le_sum hpoint
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at h
    have hK : K.card = n/L := by simp [K]
    rw [hK] at h
    linarith only [h,hcap,hm]
  have hb := shallow_size_band_step_sum (t := t) hF hs
  dsimp only at hb
  change ((shallowSizeBand F s t h).card : ℝ) ≤
    ∑ d ∈ K, (min (4*N) (N^2/((L : ℝ)*d))+(2*N/L)*min (t : ℝ) (N/d+1)+N*h/L) at hb
  have he (d : ℕ) : N^2/((L : ℝ)*d) = N*M/(d : ℝ) := by dsimp [M]; ring
  simp only [he,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at hb
  have hK : K.card = n/L := by simp [K]
  rw [hK] at hb
  have h₁ := mul_le_mul_of_nonneg_left hplus (show 0 ≤ 2*N/L by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hm (show 0 ≤ N*h/L by positivity)
  have hsum := hb.trans (add_le_add (add_le_add h₄ h₁) h₂)
  convert hsum using 1
  dsimp [M]
  ring

#print axioms shallow_size_band_log_bound

end Erdos272.Nonstarred
