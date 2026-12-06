import N15.Coordinates
import Optional.AnchorRules
import Optional.CoreRules

open scoped BigOperators

namespace Erdos272.N15

private def fivePairs (c d : Nat) : List Nat :=
  [apMask (c-2*d) d 5, apMask (c-2*d) (2*d) 2, apMask c (2*d) 2]

def exceptionalMasks : List (List Nat) :=
  (List.range 15).flatMap fun c =>
    (List.range 4).flatMap fun d =>
      ((List.range 4).filter fun e => decide (0 < d ∧ d < e ∧ 2*e ≤ c ∧ c+2*e < 15)).map
        fun e => fivePairs c d ++ fivePairs c e

def Exceptional (F : Finset Nat) : Prop :=
  ∃ L ∈ exceptionalMasks, L.toFinset ⊆ F

def compatibleList (rel : Nat → Bool) (L : List Nat) : Bool :=
  L.all (fun a => L.all fun b => a == b || rel (a &&& b))

private def coreTraces (cores L : List Nat) : List Nat :=
  cores.filter fun c => L.any (contained c)

def lacksAnchors (L : List Nat) (anchors : List (List Nat)) : Bool :=
  !(anchors.any fun a => a.all (fun x => L.contains x))

private def supportOK (n : Nat) (rel : Nat → Bool) (cores : List Nat)
    (anchors : List (List Nat)) (L : List Nat) : Bool :=
  compatibleList rel L && decide ((coreTraces cores L).length < 4) &&
    L.all (fun a => decide (2 ≤ setSize n a)) && lacksAnchors L anchors

def inferredRows (rel : Nat → Bool) (aps L : List Nat) : List Nat :=
  L.flatMap fun p =>
    if rel p then
      let traces := aps.filter fun t => contained t p &&
        L.all (fun b => !(contained b p) || t == b || rel (t &&& b))
      aps.filter fun c => contained c p && traces.all (fun t => t &&& c != 0)
    else []

private def termTable : Array (List Nat) :=
  let B := positiveFeatures ++ negativeFeatures
  ((List.range (2^15)).map fun s =>
    if oddMasks.contains s then B.filter fun b => rowCoefficient s b != 0 else []).toArray

private def terms (s : Nat) : List Nat := termTable[s]?.getD []

def forcedRows (terms : Nat → List Nat) (S : List Nat) : List Nat :=
  (S.flatMap terms).filter fun b =>
    (S.filter fun s => (terms s).contains b).length == 1

private def scanSupports (ok terminal : List Nat → Bool) :
    List Nat → List Nat → Bool
  | done, [] => done.isEmpty || terminal done
  | done, a :: rest => scanSupports ok terminal done rest &&
    (!ok (a :: done) || scanSupports ok terminal (a :: done) rest)

private def ok : List Nat → Bool :=
  supportOK 15 (apFromTable 15 (apLookup 15)) (apMasks 15 7)
    (exceptionalMasks ++ (List.range 7).map nineAnchors)

private def infer : List Nat → List Nat :=
  inferredRows (apFromTable 15 (apLookup 15)) (allAPs 15)

private def terminal (S : List Nat) : Bool :=
  let known := S ++ forcedRows terms S
  !ok known || !ok (known ++ infer known)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem supportScan_checked : scanSupports ok terminal [] oddMasks = true := by
  native_decide

private theorem scan_at_selected (ok terminal : List Nat → Bool) (keep : Nat → Bool)
    (hok : ∀ L : List Nat, (∀ x ∈ L, keep x = true) → ok L = true)
    (done rest : List Nat) (hdone : ∀ x ∈ done, keep x = true)
    (h : scanSupports ok terminal done rest = true) :
    let S := (rest.filter keep).reverse ++ done
    S.isEmpty || terminal S := by
  induction rest generalizing done with
  | nil => simpa [scanSupports] using h
  | cons a rest ih =>
    simp only [scanSupports, Bool.and_eq_true, Bool.or_eq_true] at h
    cases he : keep a
    · simpa [List.filter_cons, he] using ih done hdone h.1
    · have hd : ∀ x ∈ a :: done, keep x = true := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact he
        · exact hdone x hx
      have hs := h.2.resolve_left (by rw [hok _ hd]; decide)
      simpa [List.filter_cons, he, List.reverse_cons, List.append_assoc] using ih (a :: done) hd hs

private theorem coreTraces_card_lt {F : Finset Nat} {L : List Nat}
    (hnodup : (apMasks 15 7).Nodup) (hf : (coveredSeven F).card < 4) (hL : L.toFinset ⊆ F) :
    (coreTraces (apMasks 15 7) L).length < 4 := by
  have hsub : (coreTraces (apMasks 15 7) L).toFinset ⊆ coveredSeven F := by
    intro c hc
    obtain ⟨hc, hw⟩ := List.mem_filter.mp (List.mem_toFinset.mp hc)
    obtain ⟨a, ha, hca⟩ := List.any_eq_true.mp hw
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hc, a, hL (List.mem_toFinset.mpr ha), hca⟩
  have h := Finset.card_le_card hsub
  have hlen := List.toFinset_card_of_nodup (hnodup.filter (fun c => L.any (contained c)))
  change (coreTraces (apMasks 15 7) L).toFinset.card = (coreTraces (apMasks 15 7) L).length at hlen
  have hlt := hf
  omega

private theorem supportOK_of_family {F : Finset Nat} {L : List Nat}
    {exceptions : List (List Nat)}
    (hnodup : (apMasks 15 7).Nodup) (hv : Valid 15 F) (htwo : MinTwo 15 F)
    (hF : (coveredSeven F).card < 4) (hN : ¬ ForcedNine 15 F)
    (hE : ∀ e ∈ exceptions, ¬ e.toFinset ⊆ F)
    (hL : L.toFinset ⊆ F) :
    supportOK 15 (apFromTable 15 (apLookup 15)) (apMasks 15 7)
      (exceptions ++ (List.range 7).map nineAnchors) L = true := by
  simp only [supportOK, compatibleList, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    decide_eq_true_eq, apFromTable_eq, beq_iff_eq]
  refine ⟨⟨⟨?_, coreTraces_card_lt hnodup hF hL⟩, ?_⟩, ?_⟩
  · intro a ha b hb
    by_cases h : a = b
    · exact Or.inl h
    · exact Or.inr (hv.2 a (hL (List.mem_toFinset.mpr ha)) b (hL (List.mem_toFinset.mpr hb)) h)
  · exact fun a ha => htwo a (hL (List.mem_toFinset.mpr ha))
  · unfold lacksAnchors
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro he
    obtain ⟨e, he, hsub⟩ := List.any_eq_true.mp he
    have hs : e.toFinset ⊆ F := fun a ha => hL
      (List.mem_toFinset.mpr (List.contains_iff_mem.mp
        (List.all_eq_true.mp hsub a (List.mem_toFinset.mp ha))))
    rcases List.mem_append.mp he with he | he
    · exact hE e he hs
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
      exact hN ⟨a, by have hlt := List.mem_range.mp ha; omega, hs⟩

theorem inferredRows_subset {n : Nat} {F : Finset Nat} {L : List Nat}
    (hv : Valid n F) (hm : MaximalValid n F) (hzero : isAP n 0 = false)
    (hinter : ∀ a b, isAP n a = true → isAP n b = true → a &&& b = 0 ∨ isAP n (a &&& b) = true)
    (hL : L.toFinset ⊆ F) :
    (inferredRows (apFromTable n (apLookup n)) (allAPs n) L).toFinset ⊆ F := by
  intro c hc
  obtain ⟨p, hp, hc⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hc)
  have hpF := hL (List.mem_toFinset.mpr hp)
  rw [apFromTable_eq] at hc
  split at hc
  next hap =>
    obtain ⟨hcAP, hcp⟩ := List.mem_filter.mp hc
    have hcap : isAP n c = true := List.contains_iff_mem.mpr hcAP
    have hcpos : 0 < c := Nat.pos_of_ne_zero (fun h => by simp [h, hzero] at hcap)
    rw [Bool.and_eq_true] at hcp
    obtain ⟨hcontain, htrace⟩ := hcp
    refine (coveredAP_mem_iff_hits hv hm hpF hcap hcontain hcpos hzero hinter).mpr ?_
    intro x hx
    have htAP : isAP n (x &&& p) = true := by
      by_cases he : x = p
      · simpa [he] using hap
      · exact hv.2 x hx p hpF he
    have ht : x &&& p ∈ (allAPs n).filter (fun t => contained t p &&
        L.all (fun b => !(contained b p) || t == b ||
          apFromTable n (apLookup n) (t &&& b))) := by
      apply List.mem_filter.mpr
      refine ⟨List.contains_iff_mem.mp htAP, ?_⟩
      rw [Bool.and_eq_true]
      constructor
      · apply beq_iff_eq.mpr
        simp only [contained, Nat.and_comm p (x &&& p), Nat.and_assoc, Nat.and_self]
      · apply List.all_eq_true.mpr
        intro b hb
        by_cases hbp : contained b p = true
        · have heq : (x &&& p) &&& b = x &&& b := by
            rw [Nat.and_assoc, Nat.and_comm p b, beq_iff_eq.mp hbp]
          by_cases he : x = b
          · have hxb : x &&& p = b := by rw [he]; exact beq_iff_eq.mp hbp
            simp [hxb]
          · simp [heq, apFromTable_eq, hv.2 x hx b (hL (List.mem_toFinset.mpr hb)) he]
        · simp [Bool.eq_false_iff.mpr hbp]
    have hhit := List.all_eq_true.mp htrace (x &&& p) ht
    rw [Nat.and_assoc, Nat.and_comm p c, beq_iff_eq.mp hcontain] at hhit
    simpa using hhit
  next => simp at hc

private theorem terms_mem {s b : Nat} (hs : s < 2^15) (ho : s ∈ oddMasks) :
    b ∈ terms s ↔ b ∈ featureBasis ∧ rowCoefficient s b ≠ 0 := by
  have hr : s < 32768 := hs
  simp [terms, termTable, List.getElem?_toArray, List.getElem?_map, List.getElem?_range hr,
    ho, featureBasis, List.mem_toFinset, or_and_right]

theorem apIntersection15 : ∀ a b, isAP 15 a = true → isAP 15 b = true →
    a &&& b = 0 ∨ isAP 15 (a &&& b) = true := by
  have h : ∀ a ∈ allAPs 15, ∀ b ∈ allAPs 15,
      a &&& b = 0 ∨ apFromTable 15 (apLookup 15) (a &&& b) = true := by native_decide
  intro a b ha hb
  simpa only [apFromTable_eq] using h a (List.contains_iff_mem.mp ha) b (List.contains_iff_mem.mp hb)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallIsSingleton15 : ∀ a ∈ Finset.range (2^15),
    0 < a → setSize 15 a < 2 → ∃ i : Fin 15, a = 2^i.val := by
  native_decide

theorem minTwo15 {F : Finset Nat} (hv : Valid 15 F) (hstar : ¬ Starred 15 F) : MinTwo 15 F := by
  refine minTwo_of_nonstar F hv hstar smallIsSingleton15 ?_
  intro i a _ h
  rcases h with rfl | h
  · simp [contained]
  · cases hb : a.testBit i.val
    · simp [Nat.and_two_pow, hb, show isAP 15 0 = false by decide] at h
    · simp [contained, Nat.two_pow_and, hb]

set_option maxHeartbeats 2000000 in
theorem rankReduction15 {F : Finset Nat} (hv : Valid 15 F) (hm : MaximalValid 15 F)
    (hstar : ¬ Starred 15 F) (hlarge : 110 ≤ F.card) :
    Exceptional F ∨ ForcedNine 15 F ∨ 4 ≤ (coveredSeven F).card := by
  classical
  by_cases hne : Exceptional F
  · exact Or.inl hne
  by_cases hnn : ForcedNine 15 F
  · exact Or.inr (Or.inl hnn)
  by_cases hfour : 4 ≤ (coveredSeven F).card
  · exact Or.inr (Or.inr hfour)
  exfalso
  have hcores := Nat.lt_of_not_ge hfour
  have hfew : (coveredSeven F).card ≤ 3 := by omega
  obtain ⟨w, hdep, hnonAP, a, ha, haodd, hwa⟩ :=
    oversized_few_cores_has_five_nine_dependence hv hlarge hfew
  let U := F.filter fun s => isAP 15 s = true
  let keep : Nat → Bool := fun s => decide (s ∈ U ∧ w s ≠ 0)
  let S := (oddMasks.filter keep).reverse
  have hs (s : Nat) : s ∈ S ↔ s ∈ oddMasks ∧ s ∈ U ∧ w s ≠ 0 := by simp [S, keep]
  have hsum (t : Nat) (ht : t ∈ featureBasis) : ∑ s ∈ U, w s * incidenceRow s t = 0 := by
    change ∑ s ∈ F.filter (fun s => isAP 15 s = true), w s * incidenceRow s t = 0
    calc
      _ = ∑ s ∈ F, w s * incidenceRow s t := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro s hsf
        cases hn : isAP 15 s
        · simp [hn, hnonAP s hsf hn]
        · simp [hn]
      _ = 0 := hdep t ht
  have hrows (s : Nat) (hsU : s ∈ U) (t : Nat) (ht : t ∈ featureBasis) :
      incidenceRow s t = ∑ b ∈ featureBasis, (rowCoefficient s b : ℝ) * incidenceRow b t := by
    obtain ⟨hsF, hsAP⟩ := Finset.mem_filter.mp hsU
    exact rowCoefficient_substitution (ap_member_basis_or_five_nine hsF hsAP hfew) ht
  have hok (L : List Nat) (hL : L.toFinset ⊆ F) : ok L = true :=
    supportOK_of_family (by native_decide) hv (minTwo15 hv hstar) hcores hnn
      (fun e he hs => hne ⟨e, he, hs⟩) hL
  have hterm (s : Nat) (h : s ∈ S) (b : Nat) :
      b ∈ terms s ↔ b ∈ featureBasis ∧ rowCoefficient s b ≠ 0 := by
    obtain ⟨ho, hU, _⟩ := (hs s).mp h
    exact terms_mem (hv.1 s (Finset.mem_filter.mp hU).1).2 ho
  have hforce : (forcedRows terms S).toFinset ⊆ F := by
    intro b hb
    have hc := (List.mem_filter.mp (List.mem_toFinset.mp hb)).2
    obtain ⟨u, he⟩ := List.length_eq_one_iff.mp (beq_iff_eq.mp hc)
    have hu : u ∈ S.filter (fun s => (terms s).contains b) := by rw [he]; simp
    obtain ⟨hu, hub⟩ := List.mem_filter.mp hu
    obtain ⟨hB, hcoef⟩ := (hterm u hu b).mp (List.contains_iff_mem.mp hub)
    obtain ⟨_, huU, hwu⟩ := (hs u).mp hu
    suffices hbU : b ∈ U from (Finset.mem_filter.mp hbU).1
    have hnz : w u * (rowCoefficient u b : ℝ) ≠ 0 := mul_ne_zero hwu (Int.cast_ne_zero.mpr hcoef)
    refine uniquely_contributing_feature_mem U featureBasis w
      (fun s b => (rowCoefficient s b : ℝ)) hrows hsum (a := u) (b := b) huU hB
      (fun _ _ hb' => rowCoefficient_diagonal hb') hnz ?_
    intro s hsU hsb hne'
    by_cases hw : w s = 0
    · simp [hw]
    have hsF := Finset.mem_filter.mp hsU
    have hodd := (ap_member_basis_or_five_nine hsF.1 hsF.2 hfew).resolve_left hsb
    have hsS := (hs s).mpr ⟨hodd, hsU, hw⟩
    by_cases hz : rowCoefficient s b = 0
    · simp [hz]
    have hmem : s ∈ S.filter (fun r => (terms r).contains b) :=
      List.mem_filter.mpr ⟨hsS, List.contains_iff_mem.mpr ((hterm s hsS b).mpr ⟨hB, hz⟩)⟩
    rw [he] at hmem
    exact (hne' (List.mem_singleton.mp hmem)).elim
  let known := S ++ forcedRows terms S
  have hS : S.toFinset ⊆ F := fun s hs' =>
    (Finset.mem_filter.mp ((hs s).mp (List.mem_toFinset.mp hs')).2.1).1
  have hk : known.toFinset ⊆ F := by
    rw [List.toFinset_append]
    exact Finset.union_subset hS hforce
  have hi := inferredRows_subset hv hm (by decide) apIntersection15 hk
  have hfull : (known ++ infer known).toFinset ⊆ F := by
    rw [List.toFinset_append]
    exact Finset.union_subset hk hi
  have hpick := scan_at_selected ok terminal keep
    (fun L hL => hok L (fun s hs' => Finset.mem_of_mem_filter s
      (show s ∈ U ∧ w s ≠ 0 from of_decide_eq_true (hL s (List.mem_toFinset.mp hs'))).1))
    [] oddMasks (by simp) supportScan_checked
  have hpick : (S.isEmpty || terminal S) = true := by simpa [S] using hpick
  have haAP : isAP 15 a = true := by
    cases h : isAP 15 a
    · exact (hwa (hnonAP a ha h)).elim
    · rfl
  have haS := (hs a).mpr ⟨haodd, Finset.mem_filter.mpr ⟨ha, haAP⟩, hwa⟩
  have hSnonempty : S.isEmpty = false := List.isEmpty_eq_false_iff_exists_mem.mpr ⟨a, haS⟩
  have ht : terminal S = false := by
    change (!ok known || !ok (known ++ infer known)) = false
    rw [hok known hk, hok (known ++ infer known) hfull]
    rfl
  simp [ht, hSnonempty] at hpick

end Erdos272.N15

#print axioms Erdos272.N15.rankReduction15
