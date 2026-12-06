import N15.TightRank

open scoped BigOperators

namespace Erdos272.N15

/-- Independent rows require at least as many distinct column signatures as rows. -/
theorem rank_le_distinct_signatures {I J S : Type*} [Fintype I] [Fintype J] [DecidableEq S]
    (P : I → J → ℝ) (signature : J → S) (independent : Function.Injective (rowCombination P))
    (agrees : ∀ j k, signature j = signature k → ∀ i, P i j = P i k) :
    Fintype.card I ≤ (Finset.univ.image signature).card := by
  classical
  let columns := Finset.univ.image signature
  have preimage (s : columns) := Finset.mem_image.mp s.property
  let representative (s : columns) : J := Classical.choose (preimage s)
  let Q (i : I) (s : columns) : ℝ := P i (representative s)
  have hQ : Function.Injective (rowCombination Q) := by
    intro u v h
    apply independent
    funext j
    let s : columns := ⟨signature j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
    have hs : signature (representative s) = signature j := (Classical.choose_spec (preimage s)).2
    have hq := congrFun h s
    change (∑ i, u i * P i (representative s)) = ∑ i, v i * P i (representative s) at hq
    change (∑ i, u i * P i j) = ∑ i, v i * P i j
    have hp (i : I) := agrees (representative s) j hs i
    simpa only [hp] using hq
  simpa only [Module.finrank_pi, Module.finrank_self, mul_one, Fintype.card_coe, columns]
    using LinearMap.finrank_le_finrank_of_injective hQ

/-- A branch may require a hit when omitting it would leave too few signatures for full row rank. -/
theorem rank_signature_hit {α J : Type*} [DecidableEq α] [Fintype J]
    (F live hit : Finset α) (support : J → Finset α) (subset : F ⊆ live)
    (independent : Function.Injective (rowCombination
      (fun (a : F) j => if a.val ∈ support j then (1 : ℝ) else 0)))
    (small : (Finset.univ.image (fun j => support j ∩ (live \ hit))).card < F.card) :
    ∃ a ∈ F, a ∈ hit := by
  classical
  by_contra avoids
  have ha (a : F) : a.val ∈ live \ hit :=
    Finset.mem_sdiff.mpr ⟨subset a.property, fun hm => avoids ⟨a.val, a.property, hm⟩⟩
  have agrees (j k : J) (hj : support j ∩ (live \ hit) = support k ∩ (live \ hit)) (a : F) :
      (if a.val ∈ support j then (1 : ℝ) else 0) = (if a.val ∈ support k then 1 else 0) := by
    have hmem : a.val ∈ support j ∩ (live \ hit) ↔ a.val ∈ support k ∩ (live \ hit) := by rw [hj]
    simp only [Finset.mem_inter, ha a, and_true] at hmem
    exact if_congr hmem rfl rfl
  have h := rank_le_distinct_signatures _ (fun j => support j ∩ (live \ hit)) independent agrees
  rw [Fintype.card_coe] at h
  exact (not_le_of_gt small) h

end Erdos272.N15

#print axioms Erdos272.N15.rank_signature_hit
