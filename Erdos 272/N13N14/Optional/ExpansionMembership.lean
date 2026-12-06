import Optional.CoreRules

namespace Erdos272

theorem maximalExtension_omits {n d p b : Nat} {F : Finset Nat}
    (hv : Valid n F) (hn : ¬ Starred n F) (hp : p ∈ F)
    (hb : b ∈ F) (hbd : b ≠ d) (hbad : isAP n (b &&& d) = false) :
    ∃ G : Finset Nat, Valid n G ∧ MaximalValid n G ∧ ¬ Starred n G ∧ p ∈ G ∧ d ∉ G := by
  obtain ⟨G, hFG, hG, hm⟩ := maximalExtension n F hv
  refine ⟨G, hG, hm, ?_, hFG hp, ?_⟩
  · rintro ⟨i, hi⟩
    exact hn ⟨i, fun a ha => hi a (hFG ha)⟩
  · intro hd
    have hc := hG.2 b (hFG hb) d hd hbd
    simp [hbad] at hc

private theorem expansionMembership_counterexample {n : Nat}
    (hn : n = 13 ∨ n = 14) {k : Nat} (hk : k = 4 ∨ k = 8) :
    ∃ G : Finset Nat, Valid n G ∧ MaximalValid n G ∧ ¬ Starred n G ∧
      apMask 0 1 (k+1) ∈ G ∧ apMask 0 1 k ∉ G := by
  let F := [apMask 0 1 (k+1), 2^k + 2^(k+1), 1 + 2^(k+1)].toFinset
  have h : Valid n F ∧ ¬ Starred n F ∧ apMask 0 1 (k+1) ∈ F ∧
      2^k + 2^(k+1) ∈ F ∧ 2^k + 2^(k+1) ≠ apMask 0 1 k ∧
      isAP n ((2^k + 2^(k+1)) &&& apMask 0 1 k) = false := by
    rcases hn with rfl | rfl <;> rcases hk with rfl | rfl <;> unfold Valid Starred <;>
      native_decide
  exact maximalExtension_omits h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2

theorem fiveTermExpansion_missing_row {n : Nat} (hn : n = 13 ∨ n = 14) :
    ∃ G : Finset Nat, Valid n G ∧ MaximalValid n G ∧ ¬ Starred n G ∧
      apMask 0 1 5 ∈ G ∧ apMask 0 1 4 ∉ G :=
  expansionMembership_counterexample hn (Or.inl rfl)

theorem nineTermExpansion_missing_row {n : Nat} (hn : n = 13 ∨ n = 14) :
    ∃ G : Finset Nat, Valid n G ∧ MaximalValid n G ∧ ¬ Starred n G ∧
      apMask 0 1 9 ∈ G ∧ apMask 0 1 8 ∉ G :=
  expansionMembership_counterexample hn (Or.inr rfl)

end Erdos272
