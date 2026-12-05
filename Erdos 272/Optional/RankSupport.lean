import Optional.RankRows

open scoped BigOperators

namespace Erdos272

private def compatibleList (rel : Nat → Bool) (L : List Nat) : Bool :=
  L.all (fun a => L.all fun b => a == b || rel (a &&& b))

private def coreTraces (cores L : List Nat) : List Nat :=
  cores.filter fun c => L.any (contained c)

private def lacksAnchors (L : List Nat) (anchors : List (List Nat)) : Bool :=
  !(anchors.any fun a => a.all (fun x => L.contains x))

private def supportOK (n : Nat) (rel : Nat → Bool) (cores : List Nat)
    (anchors : List (List Nat)) (L : List Nat) : Bool :=
  compatibleList rel L && decide ((coreTraces cores L).length < 4) &&
    L.all (fun a => decide (2 ≤ setSize n a)) && lacksAnchors L anchors

private def inferredRows (rel : Nat → Bool) (aps L : List Nat) : List Nat :=
  L.flatMap fun p =>
    if rel p then
      let traces := aps.filter fun t => contained t p &&
        L.all (fun b => !(contained b p) || t == b || rel (t &&& b))
      aps.filter fun c => contained c p && traces.all (fun t => t &&& c != 0)
    else []

private def featureTerms (n : Nat) (B : List Nat) (s : Nat) : List Nat :=
  B.filter fun b => basisCoefficient n s b != 0

private def termTable (n : Nat) (odd B : List Nat) : Array (List Nat) :=
  ((List.range (2^n)).map fun s =>
    if odd.contains s then featureTerms n B s else []).toArray

private def forcedRows (terms : Nat → List Nat) (S : List Nat) : List Nat :=
  (S.flatMap terms).filter fun b =>
    (S.filter fun s => (terms s).contains b).length == 1

private def scanSupports (ok terminal : List Nat → Bool) :
    List Nat → List Nat → Bool
  | done, [] => done.isEmpty || terminal done
  | done, a :: rest => scanSupports ok terminal done rest &&
    (!ok (a :: done) || scanSupports ok terminal (a :: done) rest)

def rankSupportScan (n : Nat) (exceptions : List (List Nat)) : Bool :=
  let aps := allAPs n
  let table := apLookup n
  let rel := apFromTable n table
  let odd := oddMasks n
  let terms := termTable n odd (fullFeatures n)
  let ok := supportOK n rel (apMasks n 7) (exceptions ++ (List.range (n-8)).map nineAnchors)
  scanSupports ok (fun S =>
    let known := S ++ forcedRows (fun s => terms[s]?.getD []) S
    !ok known || !ok (known ++ inferredRows rel aps known)) [] odd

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

private theorem coreTraces_card_lt {n : Nat} {F : Finset Nat} {L : List Nat}
    (hnodup : (apMasks n 7).Nodup) (hf : ¬ Four n F) (hL : L.toFinset ⊆ F) :
    (coreTraces (apMasks n 7) L).length < 4 := by
  have hsub : (coreTraces (apMasks n 7) L).toFinset ⊆ covered7 n F := by
    intro c hc
    obtain ⟨hc, hw⟩ := List.mem_filter.mp (List.mem_toFinset.mp hc)
    obtain ⟨a, ha, hca⟩ := List.any_eq_true.mp hw
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hc, a, hL (List.mem_toFinset.mpr ha), hca⟩
  have h := Finset.card_le_card hsub
  have hlen := List.toFinset_card_of_nodup (hnodup.filter (fun c => L.any (contained c)))
  change (coreTraces (apMasks n 7) L).toFinset.card = (coreTraces (apMasks n 7) L).length at hlen
  have hlt : (covered7 n F).card < 4 := Nat.lt_of_not_ge hf
  omega

private theorem supportOK_of_family {n : Nat} {F : Finset Nat} {L : List Nat}
    {exceptions : List (List Nat)}
    (hnodup : (apMasks n 7).Nodup) (hv : Valid n F) (htwo : MinTwo n F)
    (hF : ¬ Four n F) (hN : ¬ ForcedNine n F)
    (hE : ∀ e ∈ exceptions, ¬ e.toFinset ⊆ F)
    (hL : L.toFinset ⊆ F) :
    supportOK n (apFromTable n (apLookup n)) (apMasks n 7)
      (exceptions ++ (List.range (n-8)).map nineAnchors) L = true := by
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

private theorem inferredRows_subset {n : Nat} {F : Finset Nat} {L : List Nat}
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

private theorem terms_mem {n s b : Nat} (hs : s < 2^n) (ho : s ∈ oddMasks n) :
    b ∈ ((termTable n (oddMasks n) (fullFeatures n))[s]?.getD []) ↔
      b ∈ (fullFeatures n).toFinset ∧ basisCoefficient n s b ≠ 0 := by
  simp [termTable, List.getElem?_toArray, List.getElem?_map, List.getElem?_range hs,
    ho, featureTerms, List.mem_toFinset]

set_option maxHeartbeats 0 in
theorem ap_rows_independent_of_scan {n : Nat} (hn : n = 13 ∨ n = 14)
    {F : Finset Nat} {exceptions : List (List Nat)}
    (hscan : rankSupportScan n exceptions = true)
    (hv : Valid n F) (hm : MaximalValid n F) (hstar : ¬ Starred n F)
    (hF : ¬ Four n F) (hN : ¬ ForcedNine n F)
    (hE : ∀ e ∈ exceptions, ¬ e.toFinset ⊆ F)
    (w : Nat → ℝ)
    (hdep : ∀ t ∈ (fullFeatures n).toFinset,
      ∑ s ∈ F.filter (fun s => isAP n s = true), w s * incidenceRow s t = 0) :
    ∀ s ∈ F, isAP n s = true → w s = 0 := by
  classical
  let U := F.filter fun s => isAP n s = true
  let B := (fullFeatures n).toFinset
  let keep : Nat → Bool := fun s => decide (s ∈ U ∧ w s ≠ 0)
  let S := ((oddMasks n).filter keep).reverse
  let terms (s : Nat) : List Nat := (termTable n (oddMasks n) (fullFeatures n))[s]?.getD []
  let anchors := exceptions ++ (List.range (n-8)).map nineAnchors
  let ok := supportOK n (apFromTable n (apLookup n)) (apMasks n 7) anchors
  have hs (s : Nat) : s ∈ S ↔ s ∈ oddMasks n ∧ s ∈ U ∧ w s ≠ 0 := by
    simp [S, keep]
  have hcoords := (substituted_dependence_iff U B w
    (fun s b => (basisCoefficient n s b : ℝ))
    (fun s hs t ht => basisCoefficient_substitution hn hF (Finset.mem_filter.mp hs).1
      (Finset.mem_filter.mp hs).2 ht)).mp hdep
  have htwo : MinTwo n F := by
    rcases hn with rfl | rfl
    · exact minTwo_of_nonstar F hv hstar smallIsSingleton13 singletonForces13
    · exact minTwo_of_nonstar F hv hstar smallIsSingleton14 singletonForces14
  have hnodup : (apMasks n 7).Nodup := by
    rcases hn with rfl | rfl <;> native_decide
  have hzero : isAP n 0 = false := by rcases hn with rfl | rfl <;> decide
  have hAP : ∀ a b, isAP n a = true → isAP n b = true →
      a &&& b = 0 ∨ isAP n (a &&& b) = true := by
    rcases hn with rfl | rfl
    · exact apIntersection13
    · exact apIntersection14
  have hok (L : List Nat) (hL : L.toFinset ⊆ F) : ok L = true :=
    supportOK_of_family hnodup hv htwo hF hN hE hL
  have hterm (u : Nat) (hu : u ∈ S) (b : Nat) :
      b ∈ terms u ↔ b ∈ B ∧ basisCoefficient n u b ≠ 0 :=
    terms_mem (hv.1 u (Finset.mem_filter.mp ((hs u).mp hu).2.1).1).2 ((hs u).mp hu).1
  have hforce : (forcedRows terms S).toFinset ⊆ F := by
    intro b hb
    have hc := (List.mem_filter.mp (List.mem_toFinset.mp hb)).2
    obtain ⟨u, he⟩ := List.length_eq_one_iff.mp (beq_iff_eq.mp hc)
    have hold : u ∈ S.filter (fun s => (terms s).contains b) := by rw [he]; simp
    obtain ⟨hu, hub⟩ := List.mem_filter.mp hold
    have hbu := (hterm u hu b).mp (List.contains_iff_mem.mp hub)
    have hu' := (hs u).mp hu
    by_contra hbF
    have hsum := hcoords b hbu.1
    have hz (s : Nat) (hsU : s ∈ U) (hne : s ≠ u) :
        w s * (basisCoefficient n s b : ℝ) = 0 := by
      by_cases hws : w s = 0
      · simp [hws]
      by_cases hbasis : s ∈ B
      · have hne' : s ≠ b := fun he => hbF (he ▸ (Finset.mem_filter.mp hsU).1)
        simp [basisCoefficient, List.mem_toFinset.mp hbasis, hne']
      · have ho := ((ap_mem_basis_or_odd hn hF (Finset.mem_filter.mp hsU).1 (Finset.mem_filter.mp hsU).2)).resolve_left hbasis
        have hS := (hs s).mpr ⟨ho, hsU, hws⟩
        have hcb : basisCoefficient n s b = 0 := by
          by_cases hz : basisCoefficient n s b = 0
          · exact hz
          · exfalso
            have hmem : s ∈ S.filter (fun a => (terms a).contains b) :=
              List.mem_filter.mpr ⟨hS, List.contains_iff_mem.mpr ((hterm s hS b).mpr ⟨hbu.1, hz⟩)⟩
            rw [he] at hmem
            exact hne (by simpa using hmem)
        simp [hcb]
    rw [Finset.sum_eq_single_of_mem u hu'.2.1 hz] at hsum
    exact (mul_ne_zero hu'.2.2 (Int.cast_ne_zero.mpr hbu.2)) hsum
  have hS : S.toFinset ⊆ F := fun s hs' =>
    (Finset.mem_filter.mp ((hs s).mp (List.mem_toFinset.mp hs')).2.1).1
  let known := S ++ forcedRows terms S
  have hk : known.toFinset ⊆ F := by
    intro x hx
    exact (List.mem_append.mp (List.mem_toFinset.mp hx)).elim
      (fun h => hS (List.mem_toFinset.mpr h)) (fun h => hforce (List.mem_toFinset.mpr h))
  have hi := inferredRows_subset hv hm hzero hAP hk
  have hfull : (known ++ inferredRows (apFromTable n (apLookup n)) (allAPs n) known).toFinset ⊆ F := by
    intro x hx
    exact (List.mem_append.mp (List.mem_toFinset.mp hx)).elim
      (fun h => hk (List.mem_toFinset.mpr h)) (fun h => hi (List.mem_toFinset.mpr h))
  have hpick := scan_at_selected ok (fun C =>
    let L := C ++ forcedRows terms C
    !ok L || !ok (L ++ inferredRows (apFromTable n (apLookup n)) (allAPs n) L)) keep
    (fun L hL => hok L (fun s hs' => (Finset.mem_filter.mp
      (show s ∈ U ∧ w s ≠ 0 from of_decide_eq_true (hL s (List.mem_toFinset.mp hs'))).1).1))
    [] (oddMasks n) (by simp) hscan
  have hempty : S = [] := by
    change ((S ++ []).isEmpty || (!ok (S ++ [] ++ forcedRows terms (S ++ [])) ||
      !ok (S ++ [] ++ forcedRows terms (S ++ []) ++
      inferredRows (apFromTable n (apLookup n)) (allAPs n) (S ++ [] ++ forcedRows terms (S ++ []))))) = true at hpick
    simp only [List.append_nil] at hpick
    change (S.isEmpty || (!ok known || !ok (known ++ inferredRows (apFromTable n (apLookup n)) (allAPs n) known))) = true at hpick
    simpa [hok known hk, hok _ hfull] using hpick
  have hbas (s : Nat) (hsU : s ∈ U) (hw : w s ≠ 0) : s ∈ B := by
    rcases ap_mem_basis_or_odd hn hF (Finset.mem_filter.mp hsU).1 (Finset.mem_filter.mp hsU).2 with hb | ho
    · exact hb
    · have hc := (hs s).mpr ⟨ho, hsU, hw⟩
      simp [hempty] at hc
  intro s hsF hsAP
  have hsU : s ∈ U := Finset.mem_filter.mpr ⟨hsF, hsAP⟩
  by_contra hw
  have hb := hbas s hsU hw
  have hz := hcoords s hb
  rw [Finset.sum_eq_single_of_mem s hsU (fun a ha hn' => ?_)] at hz
  · exact hw (by simpa [basisCoefficient, List.mem_toFinset.mp hb] using hz)
  · by_cases hw' : w a = 0
    · simp [hw']
    · simp [basisCoefficient, List.mem_toFinset.mp (hbas a ha hw'), hn']

end Erdos272
