import Nonstarred.OneSidedAssemblyLean.CenterSizeBand
import Mathlib.NumberTheory.Harmonic.Bounds
import Nonstarred.OneSidedAssemblyLean.CappedHarmonic

namespace Erdos272.Nonstarred

open Finset

theorem shallow_short_step_sum_bound {n L t h : ℕ} (hn : 0 < n)
    (hL₀ : 0 < L) (hLt₀ : L ≤ t) :
    (∑ d ∈ Icc 1 (n/L), (min (2*(n : ℝ)) ((n : ℝ)^2/((L : ℝ)*d))+
      (2*(n : ℝ)/L)*min (t : ℝ) ((n : ℝ)/d+1)+(n : ℝ)*h/L+
      (h : ℝ)*n/((L : ℝ)*d))) ≤
      (n : ℝ)^2/L*(3+Real.log 2+2*Real.log (t/L))+
        (h+2 : ℝ)*n^2/L^2+(h : ℝ)*n/L*(harmonic n : ℝ) := by
  let N : ℝ := n
  let M : ℝ := N/L
  let K := Icc 1 (n/L)
  have hL : 0 < (L : ℝ) := by exact_mod_cast hL₀
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast hn
  have hM : 0 < M := div_pos hN hL
  have hLt : (L : ℝ) ≤ t := by exact_mod_cast hLt₀
  have ht : 0 < (t : ℝ) := hL.trans_le hLt
  have hm : ((n/L : ℕ) : ℝ) ≤ M := by
    apply (le_div_iff₀ hL).mpr
    dsimp [N]
    exact_mod_cast Nat.div_mul_le_self n L
  have h₂cap : (∑ d ∈ K, min (2*N) ((N*M)/(d : ℝ))) ≤ N*M*(1+Real.log 2) := by
    have hcut : N*M/(2*N) ≤ M := by
      apply (div_le_iff₀ (by positivity : 0 < 2*N)).mpr
      nlinarith only [mul_pos hN hM]
    have h := capped_harmonic_sum (C := 2*N) (M := N*M) (X := M) (by positivity)
      (by positivity) hm hcut
    have he : M*(2*N)/(N*M) = 2 := by field_simp <;> ring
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
  have hrec : (∑ d ∈ K, (1 : ℝ)/(d : ℝ)) ≤ (harmonic n : ℝ) := by
    have hsub : K ⊆ Icc 1 n := by
      intro d hd
      obtain ⟨hl,hu⟩ := mem_Icc.mp hd
      exact mem_Icc.mpr ⟨hl,hu.trans (Nat.div_le_self _ _)⟩
    have hh := sum_le_sum_of_subset_of_nonneg hsub
      (f := fun d : ℕ => (1 : ℝ)/(d : ℝ)) (fun _ _ _ => by positivity)
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div] using hh
  have hK : K.card = n/L := by simp [K]
  have h₁ := mul_le_mul_of_nonneg_left hplus (show 0 ≤ 2*N/L by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hm (show 0 ≤ N*h/L by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hrec (show 0 ≤ (h : ℝ)*N/L by positivity)
  have hs := add_le_add (add_le_add (add_le_add h₂cap h₁) h₂) h₃
  have he (d : ℕ) : N^2/((L : ℝ)*d) = N*M/(d : ℝ) := by dsimp [M]; ring
  have he' (d : ℕ) : (h : ℝ)*N/((L : ℝ)*d) = ((h : ℝ)*N/L)*(1/(d : ℝ)) := by ring
  change (∑ d ∈ K, (min (2*N) (N^2/((L : ℝ)*d))+
    (2*N/L)*min (t : ℝ) (N/d+1)+N*h/L+(h : ℝ)*N/((L : ℝ)*d))) ≤ _
  simp only [he,he',sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,hK]
  convert hs using 1
  dsimp [M,N]
  field_simp <;> ring

#print axioms shallow_short_step_sum_bound

end Erdos272.Nonstarred
