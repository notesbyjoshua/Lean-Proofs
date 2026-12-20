import Nonstarred.Cutoff820.AllOrders.CastCosts
import Nonstarred.Cutoff820.AllOrders.ReferenceStock

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset Reference
variable {n c Z s t K : ℕ} {odd : Bool}

/-- Only continuous ratios at the single reference scale occur here. -/
def ReferencePossible (L Z s : ℝ) (odd : Bool) : Prop :=
  let X := L*(819-L-Z)
  0 < firstExcess 819 s X (∑ d ∈ Icc 1 11, extra 819 L Z s X odd d) ∧
  ∀ z t K : ℕ, pitchAvailable 100 z t K → (z:ℝ)*819 ≤ 100*Z →
    0 < secondExcess 819 L s (enclosureCost 819 L Z s)
      (∑ d ∈ Icc 2 11, off 819 L Z s odd d) t K (if odd then ↑(100-2*t : ℕ) else 0)

private theorem transport_pitch {N Z z : ℕ} (h : pitchAvailable 100 z t K)
    (hz : z*N ≤ 100*Z) : pitchAvailable N Z t K := by
  have lift (k : ℕ) (hk : k ≤ z) := (Nat.mul_le_mul_right N hk).trans hz
  unfold pitchAvailable at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h
  · exact Or.inl h
  · right; left; exact ⟨h.1,h.2.1,lift 2 (by have := h.2.2; omega)⟩
  · right; right; left; exact ⟨h.1,h.2.1,lift 8 (by have := h.2.2; omega)⟩
  · right; right; right; left; exact ⟨h.1,h.2.1,lift 11 (by have := h.2.2; omega)⟩
  · right; right; right; right; left; exact ⟨h.1,h.2.1,lift 14 (by have := h.2.2; omega)⟩
  · right; right; right; right; right; left; exact ⟨h.1,h.2.1,lift 19 (by have := h.2.2; omega)⟩
  · right; right; right; right; right; right; left; exact ⟨h.1,h.2.1,lift 21 (by have := h.2.2; omega)⟩
  · right; right; right; right; right; right; right; left; exact ⟨h.1,h.2.1,lift 27 (by have := h.2.2; omega)⟩
  · right; right; right; right; right; right; right; right; exact ⟨h.1,h.2.1,lift 34 (by have := h.2.2; omega)⟩

set_option maxHeartbeats 1000000 in
theorem normalize_middle (hn : 820 ≤ n) (hc : c ∈ Icc 1 n) (hz : c+Z ≤ n)
    (hl : 17*(n-1) < 200*s) (hu : 25*s < 7*(n-1)) (h : MiddlePossible n c Z s odd) :
    ∃ L z a : ℝ, 0 ≤ L ∧ 0 ≤ z ∧ L+z ≤ 819 ∧ 17*819 ≤ 200*a ∧
      25*a ≤ 7*819 ∧ ReferencePossible L z a odd := by
  let N : ℝ := ↑(n-1 : ℕ)
  let L : ℝ := ↑(c-1 : ℕ)
  let q : ℝ := 819/N
  have hc' := mem_Icc.mp hc
  have hN : 819 ≤ N := by unfold N; exact_mod_cast (show 819 ≤ n-1 by omega)
  have hn₀ : 0 < N := by linarith
  have hq : 0 < q := by unfold q; positivity
  have hq₁ : q ≤ 1 := (div_le_one hn₀).mpr hN
  have he : q*N = 819 := div_mul_cancel₀ _ hn₀.ne'
  have hL : 0 ≤ L := Nat.cast_nonneg _
  have hZ : (0:ℝ) ≤ Z := by positivity
  have hB : L+Z ≤ N := by
    unfold L N
    exact_mod_cast (show c-1+Z ≤ n-1 by omega)
  have hlo : 17*819 ≤ 200*(q*s) := by
    have hh : 17*N ≤ 200*(s:ℝ) := by unfold N; exact_mod_cast hl.le
    linarith only [mul_le_mul_of_nonneg_left hh hq.le,he]
  have hhi : 25*(q*s) ≤ 7*819 := by
    have hh : 25*(s:ℝ) ≤ 7*N := by unfold N; exact_mod_cast hu.le
    linarith only [mul_le_mul_of_nonneg_left hh hq.le,he]
  refine ⟨q*L,q*Z,q*s,mul_nonneg hq.le hL,mul_nonneg hq.le hZ,?_,hlo,hhi,?_⟩
  · rw [← mul_add,← he]
    exact mul_le_mul_of_nonneg_left hB hq.le
  have hdiff : N-L-Z = ↑(n-c-Z : ℕ) := by
    unfold N L
    rw [← Nat.cast_sub (by omega : c-1 ≤ n-1),← Nat.cast_sub (by omega : Z ≤ n-1-(c-1))]
    congr 1
    omega
  let X : ℝ := pivotProduct n c Z
  have hx : q^2*X = q*L*(819-q*L-q*Z) := by
    have hX : X = L*(N-L-Z) := by
      rw [hdiff]
      exact Nat.cast_mul _ _
    rw [hX,← he]
    ring
  have hs := scale_sums hn₀.le hZ hB hq.le hq₁ (by linarith : 1 ≤ q*s) X odd (pitch_limit hn hl)
  have hj : jointArea n c Z s odd = ∑ d ∈ Icc 1 ((n-1)/(s-1)), extra N L Z s X odd d := by
    unfold jointArea
    apply sum_congr rfl
    intro d _
    unfold extra aligned
    rw [hdiff]
    rfl
  have ho : Zstock n c Z s odd = ∑ d ∈ Icc 2 ((n-1)/(s-1)), off N L Z s odd d := by
    unfold Zstock
    apply sum_congr rfl
    intro d _
    unfold off aligned
    rw [hdiff]
    rfl
  rw [← hj,← ho] at hs
  constructor
  · have hb := (mul_pos (sq_pos_of_pos hq) (first_positive hn h)).trans_le
      (scale_first hn₀.le hq.le hq₁ hs.1 s X)
    rw [he,hx] at hb
    exact hb
  · intro z t K hp hprice
    have ha : z*(n-1) ≤ 100*Z := by
      have hh : (z:ℝ)*N ≤ 100*Z := by
        by_contra! hgt
        have hlt := mul_lt_mul_of_pos_left hgt hq
        rw [← he] at hprice
        linarith only [hprice,hlt]
      unfold N at hh
      exact_mod_cast hh
    have hb := second_positive hn hc hz hu h (transport_pitch hp ha)
    have hv : (0:ℝ) ≤ (if odd then ↑(100-2*t : ℕ) else 0) := by split <;> positivity
    have ht := (mul_pos (sq_pos_of_pos hq) hb).trans_le
      (scale_second hn₀.le (by linarith : L ≤ N) (Nat.cast_nonneg t) (Nat.cast_nonneg K)
        hv hq.le hq₁ hs.2 s Z)
    rw [he] at ht
    exact ht

theorem dense_reference {F : Finset (Finset ℕ)} (hn : 820 ≤ n) (hF : Admissible n F)
    (hbig : n.choose 2 + 1 < F.card) (hd : n-1 < (shortRows F).card) :
    ∃ (odd : Bool) (L z a : ℝ), 0 ≤ L ∧ 0 ≤ z ∧ L+z ≤ 819 ∧ 17*819 ≤ 200*a ∧
      25*a ≤ 7*819 ∧ ReferencePossible L z a odd := by
  obtain ⟨c,Z,s,odd,hc,hz,hl,hu,h⟩ := dense_middle_obstruction hn hF hbig hd
  exact ⟨odd,normalize_middle hn hc hz hl hu h⟩

#print axioms normalize_middle
#print axioms dense_reference
end Erdos272.Nonstarred.Cutoff820.AllOrders
