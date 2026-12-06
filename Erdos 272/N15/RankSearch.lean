import N15.FullRank
import N15.Support
import Mathlib.Data.List.Dedup

open scoped BigOperators

namespace Erdos272.N15

private def termTable : Array (List Nat) :=
  let B := positiveFeatures ++ negativeFeatures
  ((List.range (2^15)).map fun s =>
    if rankMasks.contains s then B.filter fun b => fullRowCoefficient s b != 0 else []).toArray

private def terms (s : Nat) : List Nat := termTable[s]?.getD []

private theorem rankTerms_mem {s b : Nat} (hs : s < 2^15) (ho : s ∈ rankMasks) :
    b ∈ terms s ↔ b ∈ featureBasis ∧ fullRowCoefficient s b ≠ 0 := by
  have hr : s < 32768 := hs
  simp [terms, termTable, List.getElem?_toArray, List.getElem?_map, List.getElem?_range hr,
    ho, featureBasis, List.mem_toFinset, or_and_right]

private def compatible (rel : Nat → Bool) (a b : Nat) : Bool := a == b || rel (a &&& b)

private def possible (rel : Nat → Bool) (L : List Nat) : Bool :=
  compatibleList rel L && L.all (fun a => decide (2 ≤ setSize 15 a)) &&
    lacksAnchors L (exceptionalMasks ++ (List.range 7).map nineAnchors)

private def fixedRows (terms : Nat → List Nat) (done rest : List Nat) : List Nat :=
  (forcedRows terms done).filter fun b => !(rest.any fun s => (terms s).contains b)

private def includeKnown (L : List Nat) (catalogue : List (List Nat)) : Bool :=
  catalogue.any fun A => A.all fun a => L.contains a

private def closeKnown (rel : Nat → Bool) (aps : List Nat) (catalogue : List (List Nat)) :
    Nat → List Nat → Bool
  | 0, L => !possible rel L || includeKnown L catalogue
  | k+1, L => !possible rel L || includeKnown L catalogue ||
      closeKnown rel aps catalogue k ((L ++ inferredRows rel aps L).dedup)

private def scanRank (rel : Nat → Bool) (aps : List Nat) (terms : Nat → List Nat)
    (catalogue : List (List Nat)) : Nat → List Nat → List Nat → Bool
  | 0, done, rest => rest.isEmpty &&
      (done.isEmpty || closeKnown rel aps catalogue 4 (done ++ fixedRows terms done []))
  | k+1, done, rest =>
    let known := done ++ fixedRows terms done rest
    !possible rel known ||
      match rest with
      | [] => done.isEmpty || closeKnown rel aps catalogue 4 known
      | a :: tail =>
        scanRank rel aps terms catalogue k done tail &&
          scanRank rel aps terms catalogue k (a :: done) (tail.filter (compatible rel a))

private def scanOrder : List Nat :=
  let rel := apFromTable 15 (apLookup 15)
  let degree (a : Nat) := (rankMasks.filter (compatible rel a)).length
  rankMasks.mergeSort fun a b => decide (degree a ≤ degree b)

private theorem mem_scanOrder {a : Nat} : a ∈ scanOrder ↔ a ∈ rankMasks :=
  List.mem_mergeSort

def rankCatalogueCheck (catalogue : List (List Nat)) : Bool :=
  scanRank (apFromTable 15 (apLookup 15)) (allAPs 15) terms catalogue scanOrder.length [] scanOrder

private theorem compatible_of_mem {F : Finset Nat} (hv : Valid 15 F)
    {a b : Nat} (ha : a ∈ F) (hb : b ∈ F) :
    compatible (apFromTable 15 (apLookup 15)) a b = true := by
  simp only [compatible, Bool.or_eq_true, beq_iff_eq, apFromTable_eq]
  by_cases h : a = b
  · exact Or.inl h
  · exact Or.inr (hv.2 a ha b hb h)

private theorem possible_of_family {F : Finset Nat} {L : List Nat} (hv : Valid 15 F)
    (htwo : MinTwo 15 F) (hE : ¬ Exceptional F) (hN : ¬ ForcedNine 15 F)
    (hL : L.toFinset ⊆ F) : possible (apFromTable 15 (apLookup 15)) L = true := by
  simp only [possible, compatibleList, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨⟨fun a ha b hb => compatible_of_mem hv (hL (List.mem_toFinset.mpr ha))
    (hL (List.mem_toFinset.mpr hb)), fun a ha => htwo a (hL (List.mem_toFinset.mpr ha))⟩, ?_⟩
  unfold lacksAnchors
  rw [Bool.not_eq_true', Bool.eq_false_iff]
  intro he
  obtain ⟨A, hA, hsub⟩ := List.any_eq_true.mp he
  have hs : A.toFinset ⊆ F := fun a ha => hL (List.mem_toFinset.mpr
    (List.contains_iff_mem.mp (List.all_eq_true.mp hsub a (List.mem_toFinset.mp ha))))
  rcases List.mem_append.mp hA with hA | hA
  · exact hE ⟨A, hA, hs⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hA
    exact hN ⟨i, by have h := List.mem_range.mp hi; omega, hs⟩

private theorem closeKnown_sound {F : Finset Nat} (hv : Valid 15 F) (hm : MaximalValid 15 F)
    {catalogue : List (List Nat)}
    (hpossible : ∀ L, L.toFinset ⊆ F → possible (apFromTable 15 (apLookup 15)) L = true)
    (k : Nat) (L : List Nat) (hL : L.toFinset ⊆ F)
    (hc : closeKnown (apFromTable 15 (apLookup 15)) (allAPs 15) catalogue k L = true) :
    ∃ A ∈ catalogue, A.toFinset ⊆ F := by
  have hall (S : List Nat) (hS : S.toFinset ⊆ F) (ha : includeKnown S catalogue = true) :
      ∃ A ∈ catalogue, A.toFinset ⊆ F := by
    obtain ⟨A, hA, hs⟩ := List.any_eq_true.mp ha
    exact ⟨A, hA, fun a h => hS (List.mem_toFinset.mpr
      (List.contains_iff_mem.mp (List.all_eq_true.mp hs a (List.mem_toFinset.mp h))))⟩
  induction k generalizing L with
  | zero =>
    exact hall L hL (by simpa only [closeKnown, hpossible L hL, Bool.not_true, Bool.false_or] using hc)
  | succ k ih =>
    simp only [closeKnown, hpossible L hL, Bool.not_true, Bool.false_or, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · exact hall L hL hc
    · apply ih _ ?_ hc
      intro a ha
      have hl := List.mem_dedup.mp (List.mem_toFinset.mp ha)
      rcases List.mem_append.mp hl with he | he
      · exact hL (List.mem_toFinset.mpr he)
      · exact inferredRows_subset hv hm (by decide) apIntersection15 hL (List.mem_toFinset.mpr he)

private theorem fixedRows_subset {F : Finset Nat} (hv : Valid 15 F) {w : Nat → ℝ}
    (hcoords : ∀ b ∈ featureBasis, ∑ s ∈ apMembers F, w s * (fullRowCoefficient s b : ℝ) = 0)
    {done rest : List Nat}
    (hchosen : ∀ s ∈ done, s ∈ rankMasks ∧ s ∈ apMembers F ∧ w s ≠ 0)
    (hcover : ∀ s ∈ rankMasks, s ∈ apMembers F → w s ≠ 0 → s ∈ done ++ rest) :
    (fixedRows terms done rest).toFinset ⊆ F := by
  intro b hb
  obtain ⟨hb, hrest⟩ := List.mem_filter.mp (List.mem_toFinset.mp hb)
  have hone := (List.mem_filter.mp hb).2
  obtain ⟨u, he⟩ := List.length_eq_one_iff.mp (beq_iff_eq.mp hone)
  have hu : u ∈ done.filter (fun a => (terms a).contains b) := by rw [he]; simp
  obtain ⟨hud, hub⟩ := List.mem_filter.mp hu
  obtain ⟨huR, huF, hwu⟩ := hchosen u hud
  obtain ⟨hB, hcu⟩ := (rankTerms_mem (hv.1 u (Finset.mem_filter.mp huF).1).2 huR).mp
    (List.contains_iff_mem.mp hub)
  refine full_rank_forced_member hcoords huF hB (mul_ne_zero hwu (Int.cast_ne_zero.mpr hcu)) ?_
  intro s hs hsB hne
  by_cases hws : w s = 0
  · simp [hws]
  by_cases hcs : fullRowCoefficient s b = 0
  · simp [hcs]
  have hsR := (ap_mem_basis_or_rankMasks (Finset.mem_filter.mp hs).2).resolve_left hsB
  have hsb := List.contains_iff_mem.mpr
    ((rankTerms_mem (hv.1 s (Finset.mem_filter.mp hs).1).2 hsR).mpr ⟨hB, hcs⟩)
  rcases List.mem_append.mp (hcover s hsR hs hws) with hd | hr
  · have hm : s ∈ done.filter (fun a => (terms a).contains b) := List.mem_filter.mpr ⟨hd, hsb⟩
    rw [he] at hm
    exact (hne (List.mem_singleton.mp hm)).elim
  · have hany : (rest.any (fun a => (terms a).contains b)) = true :=
      List.any_eq_true.mpr ⟨s, hr, hsb⟩
    change (!(rest.any (fun a => (terms a).contains b))) = true at hrest
    rw [hany] at hrest
    exact Bool.noConfusion (show false = true from hrest)

set_option maxHeartbeats 2000000 in
private theorem scanRank_sound {F : Finset Nat} (hv : Valid 15 F) (hm : MaximalValid 15 F)
    {w : Nat → ℝ}
    (hcoords : ∀ b ∈ featureBasis, ∑ s ∈ apMembers F, w s * (fullRowCoefficient s b : ℝ) = 0)
    (hnz : ∃ s ∈ rankMasks, s ∈ apMembers F ∧ w s ≠ 0)
    (hpossible : ∀ L, L.toFinset ⊆ F → possible (apFromTable 15 (apLookup 15)) L = true)
    {catalogue : List (List Nat)} (k : Nat) (done rest : List Nat)
    (hchosen : ∀ s ∈ done, s ∈ rankMasks ∧ s ∈ apMembers F ∧ w s ≠ 0)
    (hrest : ∀ s ∈ rest, s ∈ rankMasks)
    (hcover : ∀ s ∈ rankMasks, s ∈ apMembers F → w s ≠ 0 → s ∈ done ++ rest)
    (hc : scanRank (apFromTable 15 (apLookup 15)) (allAPs 15) terms catalogue k done rest = true) :
    ∃ A ∈ catalogue, A.toFinset ⊆ F := by
  induction k generalizing done rest
  all_goals
    have hknown : (done ++ fixedRows terms done rest).toFinset ⊆ F := by
      rw [List.toFinset_append]
      exact Finset.union_subset
        (fun s hs => (Finset.mem_filter.mp (hchosen s (List.mem_toFinset.mp hs)).2.1).1)
        (fixedRows_subset hv hcoords hchosen hcover)
    have hposs := hpossible _ hknown
    have hnotEmpty (h : rest = []) : done.isEmpty = false := by
      obtain ⟨s, hsR, hsF, hws⟩ := hnz
      exact List.isEmpty_eq_false_iff_exists_mem.mpr ⟨s, by simpa [h] using hcover s hsR hsF hws⟩
  case zero =>
    simp only [scanRank, Bool.and_eq_true] at hc
    have he : rest = [] := List.isEmpty_iff.mp hc.1
    subst rest
    exact closeKnown_sound hv hm hpossible 4 _ hknown
      (by simpa only [hnotEmpty rfl, Bool.false_or] using hc.2)
  case succ k ih =>
    simp only [scanRank, hposs, Bool.not_true, Bool.false_or] at hc
    cases rest with
    | nil =>
      exact closeKnown_sound hv hm hpossible 4 _ hknown
        (by simpa only [hnotEmpty rfl, Bool.false_or] using hc)
    | cons a tail =>
      have haR := hrest a (List.mem_cons_self ..)
      have htR : ∀ s ∈ tail, s ∈ rankMasks := fun s hs => hrest s (List.mem_cons_of_mem _ hs)
      rw [Bool.and_eq_true] at hc
      by_cases ha : a ∈ apMembers F ∧ w a ≠ 0
      · have hchoose : ∀ s ∈ a :: done, s ∈ rankMasks ∧ s ∈ apMembers F ∧ w s ≠ 0 := by
          intro s hs
          rcases List.mem_cons.mp hs with rfl | hs
          · exact ⟨haR, ha⟩
          · exact hchosen s hs
        refine ih _ _ hchoose (fun s hs => htR s (List.mem_filter.mp hs).1) ?_ hc.2
        intro s hsR hsF hws
        rcases List.mem_append.mp (hcover s hsR hsF hws) with hs | hs
        · exact List.mem_append_left _ (List.mem_cons_of_mem _ hs)
        · rcases List.mem_cons.mp hs with rfl | hs
          · exact List.mem_append_left _ (List.mem_cons_self ..)
          · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hs,
              compatible_of_mem hv (Finset.mem_filter.mp ha.1).1 (Finset.mem_filter.mp hsF).1⟩)
      · refine ih _ _ hchosen htR ?_ hc.1
        intro s hsR hsF hws
        rcases List.mem_append.mp (hcover s hsR hsF hws) with hs | hs
        · exact List.mem_append_left _ hs
        · rcases List.mem_cons.mp hs with rfl | hs
          · exact (ha ⟨hsF, hws⟩).elim
          · exact List.mem_append_right _ hs

/-- Every positive row dependence of an anchor-free maximal nonstarred family contains a checked catalogue entry. -/
theorem rankCatalogue_sound {catalogue : List (List Nat)} (hc : rankCatalogueCheck catalogue = true)
    {F : Finset Nat} (hv : Valid 15 F) (hm : MaximalValid 15 F)
    (hstar : ¬ Starred 15 F) (hE : ¬ Exceptional F) (hN : ¬ ForcedNine 15 F)
    (v : F → ℝ) (hv0 : v ≠ 0)
    (hP : rowCombination
      (fun (a : F) (j : Fin positiveFeatures.length) => incidenceRow a.val (positiveFeatures.get j)) v = 0) :
    ∃ A ∈ catalogue, A.toFinset ⊆ F := by
  classical
  obtain ⟨w, hw, hcoords, hnonAP⟩ := positive_dependence_coordinates hv v hP
  have hnz : ∃ s ∈ rankMasks, s ∈ apMembers F ∧ w s ≠ 0 := by
    by_contra h
    apply hv0
    funext a
    change v a = 0
    rw [← hw a]
    cases he : isAP 15 a.val
    · exact hnonAP a.val a.property he
    · by_contra hwa
      exact h (rank_support_nonempty hcoords (Finset.mem_filter.mpr ⟨a.property, he⟩) hwa)
  exact scanRank_sound hv hm hcoords hnz
    (fun L => possible_of_family hv (minTwo15 hv hstar) hE hN)
    scanOrder.length [] scanOrder (by simp) (fun _ h => mem_scanOrder.mp h)
    (fun s hs _ _ => by simpa using mem_scanOrder.mpr hs) hc

end Erdos272.N15

#print axioms Erdos272.N15.rankCatalogue_sound
