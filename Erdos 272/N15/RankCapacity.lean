import N15.Support

namespace Erdos272.N15

def rankCompatible (rel : Nat → Bool) (a b : Nat) : Bool := a == b || rel (a &&& b)

def rankPool (rel : Nat → Bool) (A : List Nat) : List Nat :=
  (List.range (2^15)).filter fun a =>
    decide (2 ≤ setSize 15 a) && A.all (rankCompatible rel a)

private theorem mem_rankPool {F : Finset Nat} {A : List Nat} (hv : Valid 15 F)
    (htwo : MinTwo 15 F) (hA : A.toFinset ⊆ F) :
    F ⊆ (rankPool (apFromTable 15 (apLookup 15)) A).toFinset := by
  intro a ha
  simp only [rankPool, List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, rankCompatible, Bool.or_eq_true, beq_iff_eq, apFromTable_eq]
  refine ⟨(hv.1 a ha).2, htwo a ha, fun b hb => ?_⟩
  by_cases h : a = b
  · exact Or.inl h
  · exact Or.inr (hv.2 a ha b (hA (List.mem_toFinset.mpr hb)) h)

inductive RankCover where
  | color (classes : List (List Nat))
  | split (a : Nat) (yes no : RankCover)
  deriving Inhabited

def checkRankCover (rel : Nat → Bool) : RankCover → List Nat → Bool
  | .color C, P =>
    decide (C.length < 110) && P.mergeSort.isSublist C.flatten.mergeSort &&
      C.all (fun cls => cls.all fun a => cls.all fun b => a == b || !(rel (a &&& b)))
  | .split a yes no, P =>
    checkRankCover rel yes (P.filter (rankCompatible rel a)) &&
      checkRankCover rel no (P.filter (· != a))

theorem checkRankCover_sound {F : Finset Nat} (hv : Valid 15 F)
    (tree : RankCover) (P : List Nat) (hP : F ⊆ P.toFinset)
    (hc : checkRankCover (apFromTable 15 (apLookup 15)) tree P = true) : F.card < 110 := by
  induction tree generalizing P with
  | color C =>
    simp only [checkRankCover, Bool.and_eq_true, decide_eq_true_eq, List.isSublist_iff_sublist,
      List.all_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', apFromTable_eq] at hc
    obtain ⟨⟨hnum, hsub⟩, hind⟩ := hc
    refine (independentCover_bound F hv C ?_ ?_).trans_lt hnum
    · intro a ha
      have hm := hsub.subset (List.mem_mergeSort.mpr (List.mem_toFinset.mp (hP ha)))
      obtain ⟨cls, hm, ha⟩ := List.mem_flatten.mp (List.mem_mergeSort.mp hm)
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hm
      exact ⟨i, List.mem_toFinset.mpr ha⟩
    · intro i a ha b hb hne
      exact (hind _ (List.get_mem C i) _ (List.mem_toFinset.mp ha) _
        (List.mem_toFinset.mp hb)).resolve_left hne
  | split a yes no ihYes ihNo =>
    simp only [checkRankCover, Bool.and_eq_true] at hc
    by_cases ha : a ∈ F
    · refine ihYes _ ?_ hc.1
      intro x hx
      apply List.mem_toFinset.mpr
      apply List.mem_filter.mpr
      refine ⟨List.mem_toFinset.mp (hP hx), ?_⟩
      simp only [rankCompatible, Bool.or_eq_true, beq_iff_eq, apFromTable_eq]
      by_cases h : a = x
      · exact Or.inl h
      · exact Or.inr (hv.2 a ha x hx h)
    · refine ihNo _ ?_ hc.2
      intro x hx
      exact List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨List.mem_toFinset.mp (hP hx), bne_iff_ne.mpr (fun h => ha (h ▸ hx))⟩)

inductive RankCapacity where
  | direct (cert : RankCover)
  | avoid (point : Nat) (certs : List (Nat × RankCover))
  deriving Inhabited

def checkRankCapacity (rel : Nat → Bool) (A : List Nat) : RankCapacity → Bool
  | .direct cert => checkRankCover rel cert (rankPool rel A)
  | .avoid point certs =>
    let P := rankPool rel A
    decide (point < 15) && P.all (fun a =>
      contained (2^point) a ||
        match certs.lookup a with
        | none => false
        | some cert => checkRankCover rel cert (P.filter (rankCompatible rel a)))

theorem checkRankCapacity_sound {F : Finset Nat} {A : List Nat} (hv : Valid 15 F)
    (hstar : ¬ Starred 15 F) (hA : A.toFinset ⊆ F) (cert : RankCapacity)
    (hc : checkRankCapacity (apFromTable 15 (apLookup 15)) A cert = true) :
    F.card < 110 := by
  have hP := mem_rankPool hv (minTwo15 hv hstar) hA
  cases cert with
  | direct cert => exact checkRankCover_sound hv cert _ hP hc
  | avoid point certs =>
    simp only [checkRankCapacity, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
    obtain ⟨a, ha, havoid⟩ := nonstar_avoids hstar ⟨point, hc.1⟩
    have he := hc.2 a (List.mem_toFinset.mp (hP ha))
    simp only [havoid, Bool.false_or] at he
    split at he
    · contradiction
    · rename_i tree _
      refine checkRankCover_sound hv tree _ ?_ he
      intro x hx
      apply List.mem_toFinset.mpr
      apply List.mem_filter.mpr
      refine ⟨List.mem_toFinset.mp (hP hx), ?_⟩
      simp only [rankCompatible, Bool.or_eq_true, beq_iff_eq, apFromTable_eq]
      by_cases h : a = x
      · exact Or.inl h
      · exact Or.inr (hv.2 a ha x hx h)

end Erdos272.N15

#print axioms Erdos272.N15.checkRankCapacity_sound
