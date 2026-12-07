import Mathlib.Data.Nat.Basic
import Mathlib.Order.Interval.Finset.Basic

namespace Erdos272.Nonstarred

theorem near_star_threshold_arithmetic {n h : ℕ} (hh : 2 ≤ h) (hn : 10*h ≤ 3*n+2) :
    3*h ≤ n ∧
    (n+2)/3 + 2*h ≤ n ∧
    5*h ≤ n + n/2 + 1 ∧
    (n+1)/2 + 3*h < n + n/2 + 1 := by omega

theorem near_star_witness_size {n k : ℕ} (hk : k ≤ n) (hlarge : 3*n+2 < 10*(n-k)) :
    k+1+(3*n+2)/10 ≤ n := by omega

theorem near_star_capacity_extents {n h d t M v : ℕ}
    (ht : t = (h-1)/d) (hv : n-h < v) (hvh : h ≤ n) (hMv : v ≤ M*d)
    (hn : 10*h ≤ 3*n+2) : 7*t < 3*M := by
  have htd : t*d ≤ h-1 := by rw [ht]; exact Nat.div_mul_le_self _ _
  have hv' : n+1 ≤ v+h := by omega
  have h1 : 7*t*d ≤ 7*(h-1) := by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 7 htd
  have h2 : 3*v ≤ 3*M*d := by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 3 hMv
  have h3 : 7*t*d < 3*M*d := by omega
  exact Nat.lt_of_mul_lt_mul_right h3

theorem sharper_near_star_cancellation {root avoid ambient missing reserved exceptional fringe privatePts : ℕ}
    (hroot : root + missing + reserved ≤ ambient + exceptional)
    (havoid : avoid + exceptional ≤ reserved + fringe + 1 + privatePts)
    (homit : fringe + privatePts ≤ missing) :
    root + avoid ≤ ambient + 1 := by omega

theorem shadow_chain_count {α : Type*} [LinearOrder α] [LocallyFiniteOrder α]
    {I Z Q : Finset α} {lo hi : α} (hdis : Disjoint I Z) (hI : I ⊆ Finset.Icc lo hi)
    (hQ : Finset.Ioc lo hi ⊆ Q)
    (hZ : ∀ x ∈ Z, x ∉ Finset.Icc lo hi → x ∈ Q) :
    I.card + Z.card ≤ Q.card + 1 := by
  have hsub : (I ∪ Z).erase lo ⊆ Q := by
    intro x hx
    obtain ⟨hne, hx⟩ := Finset.mem_erase.mp hx
    by_cases h : x ∈ Finset.Icc lo hi
    · obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp h
      exact hQ (Finset.mem_Ioc.mpr ⟨lt_of_le_of_ne hlo (Ne.symm hne), hhi⟩)
    · rcases Finset.mem_union.mp hx with hx | hx
      · exact (h (hI hx)).elim
      · exact hZ x hx h
  have hcover : I ∪ Z ⊆ insert lo ((I ∪ Z).erase lo) := by
    intro x hx
    by_cases he : x = lo
    · exact Finset.mem_insert.mpr (Or.inl he)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨he,hx⟩))
  rw [← Finset.card_union_of_disjoint hdis]
  exact (Finset.card_le_card hcover).trans
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_le_card hsub) 1))

#print axioms near_star_threshold_arithmetic
#print axioms near_star_witness_size
#print axioms near_star_capacity_extents
#print axioms sharper_near_star_cancellation
#print axioms shadow_chain_count

end Erdos272.Nonstarred
