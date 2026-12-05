import Optional.CoreCoverage
import Optional.CoreDispatcher

namespace ErdosReplay
open Erdos272

private theorem pack_bit (xs : Array Nat) (i : Nat) :
    (pack xs).testBit i = true ↔ i ∈ xs := by
  have h (l : List Nat) (z : Nat) : (l.foldl add z).testBit i = true ↔
      z.testBit i = true ∨ i ∈ l := by
    induction l generalizing z with
    | nil => simp
    | cons a l ih =>
      simp only [List.foldl_cons, ih, add, Nat.testBit_or, Nat.shiftLeft_eq, one_mul,
        Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
      tauto
  simpa [pack, ← Array.foldl_toList] using h xs.toList 0

theorem samePool_sound {p q : Array Nat} (h : samePool p q = true) :
    p.toList.toFinset = q.toList.toFinset ∧ Function.Injective (fun i : Fin p.size => p[i]) := by
  simp only [samePool, Bool.and_eq_true, beq_iff_eq] at h
  have he : (indices (pack p)).toList.toFinset = p.toList.toFinset := by
    ext i
    simp only [List.mem_toFinset, Array.mem_toList, mem_indices, pack_bit]
  have hc : p.toList.toFinset.card = p.toList.length := by
    rw [← he, List.toFinset_card_of_nodup (indices_nodup _)]
    simpa only [Array.length_toList, count] using h.2
  have hd : p.toList.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp
    (show (p.toList : Multiset Nat).toFinset.card = (p.toList : Multiset Nat).card from hc)
  refine ⟨?_, fun i j hij => Fin.ext (hd.getElem_inj_iff.mp (by simpa using hij))⟩
  ext i
  simp only [List.mem_toFinset, Array.mem_toList, ← pack_bit, h.1.2]

theorem makeCore_ok {v : Nat} {s : CoreSpec} {p : Array Nat} {c : Context}
    (h : makeCore v s p = .ok c) : checkCoreSetup v s p = true ∧ c = coreContext v s p := by
  unfold makeCore at h
  split at h
  · exact ⟨by assumption, (Except.ok.inj h).symm⟩
  · contradiction

structure CoreSetupFacts (s : CoreSpec) (p : Array Nat) : Prop where
  ground : s.n = 13 ∨ s.n = 14
  mask : s.mask < 2^(coreList s.n).size
  pool : p.toList.toFinset = (coreExpected s).toList.toFinset
  unique : Function.Injective (fun i : Fin p.size => p[i])
  capacity : ∀ m < s.n, ((coreFree s).filter fun d => bit d m).size ≤ bound s.n m

theorem checkCoreSetup_sound {v : Nat} {s : CoreSpec} {p : Array Nat}
    (h : checkCoreSetup v s p = true) : CoreSetupFacts s p := by
  simp only [checkCoreSetup, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    Nat.shiftLeft_eq, one_mul] at h
  obtain ⟨⟨⟨⟨⟨_, hn⟩, hm, _⟩, _⟩, _, hp⟩, hc⟩ := h
  obtain ⟨he, hu⟩ := samePool_sound hp
  exact ⟨hn, hm, he, hu, fun m hm => of_decide_eq_true
    (Array.all_eq_true_iff_forall_mem.mp hc m (Array.mem_range.mpr hm))⟩

theorem coreAPs_mem {n a : Nat} (hn : n = 13 ∨ n = 14) :
    a ∈ coreAPs n ↔ a < 2^n ∧ isAP n a = true := by
  simp only [coreAPs, Nat.shiftLeft_eq, one_mul, Array.mem_filter, Array.mem_range]
  exact ⟨fun ⟨h, hp⟩ => ⟨h, (coreAPTable_agrees hn h).symm.trans hp⟩,
    fun ⟨h, hp⟩ => ⟨h, (coreAPTable_agrees hn h).trans hp⟩⟩

theorem coreAPs_nodup (n : Nat) : (coreAPs n).toList.Nodup := by
  simp only [coreAPs, Array.toList_filter, Array.toList_range]
  exact List.nodup_range.filter _

private theorem coreList_mem_ap {n a : Nat} (h : a ∈ coreList n) : a ∈ coreAPs n :=
  (Array.mem_filter.mp h).1

theorem selected_mem_coreList {s : CoreSpec} (hm : s.mask < 2^(coreList s.n).size)
    {a : Nat} (ha : a ∈ coreSelected s) : a ∈ coreList s.n := by
  obtain ⟨i, hi, rfl⟩ := Array.mem_map.mp ha
  have hb := indices_bound hm hi
  exact Array.mem_iff_getElem.mpr ⟨i, hb, (getElem!_pos (coreList s.n) i hb).symm⟩

private theorem full_bound (n : Nat) : full n < 2^n := by
  simp only [full, Nat.shiftLeft_eq, one_mul]
  exact Nat.sub_lt (Nat.two_pow_pos n) (by decide)

theorem excluded_mem_coreList {s : CoreSpec} {a : Nat} (ha : a ∈ coreExcluded s) :
    a ∈ coreList s.n := by
  obtain ⟨i, hi, rfl⟩ := Array.mem_map.mp ha
  have hb := indices_bound ((diff_le_left ..).trans_lt (full_bound _)) hi
  exact Array.mem_iff_getElem.mpr ⟨i, hb, (getElem!_pos (coreList s.n) i hb).symm⟩

theorem coreList_nodup (n : Nat) : (coreList n).toList.Nodup := by
  rw [coreList, Array.toList_filter]
  exact (coreAPs_nodup n).filter _

theorem excluded_not_selected {s : CoreSpec} (hm : s.mask < 2^(coreList s.n).size)
    {a : Nat} (ha : a ∈ coreExcluded s) : a ∉ coreSelected s := by
  intro hsel
  obtain ⟨j, hj, rfl⟩ := Array.mem_map.mp ha
  obtain ⟨i, hi, he⟩ := Array.mem_map.mp hsel
  have hi' := indices_bound hm hi
  have hj' := indices_bound ((diff_le_left ..).trans_lt (full_bound _)) hj
  rw [getElem!_pos (coreList s.n) i hi', getElem!_pos (coreList s.n) j hj'] at he
  have hij : i = j := (coreList_nodup s.n).getElem_inj_iff.mp (by simpa using he)
  subst i
  have hbit := mem_indices.mp hi
  have hz := mem_indices.mp hj
  simp [diff, Nat.testBit_xor, Nat.testBit_and, hbit] at hz

private theorem core_memberPat {s : CoreSpec} {F : Finset Nat} (h : FitsCore s F)
    (hp : 0 ≤ s.memberPat) {j : Nat} (hj : j < (coreSelected s).size) :
    bit s.memberPat.toNat j = true ↔ (coreSelected s)[j]! ∈ F := by
  simpa only [coreBit_eq, listedCores, Array.getElem_toList, getElem!_pos (coreSelected s) j hj]
    using h.2.2 hp ⟨j, by simpa [listedCores] using hj⟩

private theorem core_selected_has_cover {s : CoreSpec} {F : Finset Nat} (h : FitsCore s F)
    {a : Nat} (ha : a ∈ coreSelected s) : ∃ b ∈ F, contained a b = true :=
  (Finset.mem_filter.mp (h.1 (List.mem_toFinset.mpr (Array.mem_toList.mpr ha)))).2

private theorem core_excluded_no_cover {s : CoreSpec} {F : Finset Nat} (h : FitsCore s F)
    (hn : s.n = 13 ∨ s.n = 14) (hm : s.mask < 2^(coreList s.n).size) (he : s.isExact = true)
    {a : Nat} (ha : a ∈ coreExcluded s) {x : Nat} (hx : x ∈ F) : contained a x = false := by
  apply Bool.eq_false_iff.mpr
  intro hsub
  have hc : a ∈ (apMasks s.n 7).toFinset := by
    rw [← coreList_eq hn]
    exact List.mem_toFinset.mpr (Array.mem_toList.mpr (excluded_mem_coreList ha))
  exact excluded_not_selected hm ha
    (Array.mem_toList.mp (List.mem_toFinset.mp (h.2.1 he (Finset.mem_filter.mpr ⟨hc, x, hx, hsub⟩))))

theorem ground_inter {n : Nat} (hn : n = 13 ∨ n = 14) :
    ∀ a b, isAP n a = true → isAP n b = true →
      a &&& b = 0 ∨ isAP n (a &&& b) = true := by
  rcases hn with rfl | rfl
  · exact apIntersection13
  · exact apIntersection14

theorem ground_zero {n : Nat} (hn : n = 13 ∨ n = 14) : isAP n 0 = false := by
  rcases hn with rfl | rfl <;> native_decide

theorem expected_contains_family {s : CoreSpec} {F : Finset Nat} (hn : s.n = 13 ∨ s.n = 14)
    (hm : s.mask < 2^(coreList s.n).size) (hv : Valid s.n F) (hs : ¬ Starred s.n F)
    (hfit : FitsCore s F) : F ⊆ (coreExpected s).toList.toFinset := by
  have htwo : MinTwo s.n F := by
    rcases hn with h | h
    · rw [h] at hv hs ⊢
      exact minTwo_of_nonstar F hv hs smallIsSingleton13 singletonForces13
    · rw [h] at hv hs ⊢
      exact minTwo_of_nonstar F hv hs smallIsSingleton14 singletonForces14
  intro x hx
  have hb := (hv.1 x hx).2
  simp only [List.mem_toFinset, Array.mem_toList, coreExpected, Array.mem_filter, Array.mem_range,
    Nat.shiftLeft_eq, one_mul, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq]
  refine ⟨hb, ⟨⟨⟨by simpa only [(corePrimitives_agree hn hb).2] using htwo x hx, ?_⟩, ?_⟩, ?_⟩⟩
  · apply Array.all_eq_true_iff_forall_mem.mpr
    intro d hd
    have hap := (coreAPs_mem hn |>.mp (coreList_mem_ap (selected_mem_coreList hm hd))).2
    obtain ⟨b, hb', hd'⟩ := core_selected_has_cover hfit hd
    have h := compatible_with_covered_core hv hx hb' hap hd' (ground_inter hn)
    simpa only [Bool.or_eq_true, beq_iff_eq, coreAPTable_agrees hn (Nat.and_le_left.trans_lt hb)] using h
  · by_cases he : s.isExact = true
    · right
      apply Array.all_eq_true_iff_forall_mem.mpr
      intro d hd
      simpa only [Bool.not_eq_true', submask] using core_excluded_no_cover hfit hn hm he hd hx
    · exact Or.inl (Bool.eq_false_iff.mpr he)
  · by_cases hp : s.memberPat < 0
    · exact Or.inl hp
    · right
      apply Array.all_eq_true_iff_forall_mem.mpr
      intro j hj
      have hj' := Array.mem_range.mp hj
      have ht := core_memberPat hfit (Int.le_of_not_gt hp) hj'
      split
      next h =>
        by_cases he : x = (coreSelected s)[j]!
        · simp [he]
        · simp [coreAPTable_agrees hn (Nat.and_le_left.trans_lt hb),
            hv.2 x hx _ (ht.mp h) he]
      next h =>
        exact bne_iff_ne.mpr (fun he => h (ht.mpr (he ▸ hx)))

theorem coreContext_adjacency {s : CoreSpec} {v : Nat} {p : Array Nat}
    (hn : s.n = 13 ∨ s.n = 14)
    (hp : ∀ i : Fin p.size, p[i] < 2^s.n)
    (hu : Function.Injective (fun i : Fin p.size => p[i])) :
    CoreAdjacency (coreContext v s p) := by
  intro i j
  change ((graph p (apTable s.n))[i.val]!).testBit j.val = true ↔
    p[i] ≠ p[j] ∧ isAP s.n (p[i] &&& p[j]) = true
  have hi : i.val < (graph p (apTable s.n)).size := by simp only [graph, Array.size_map, Array.size_range]; exact i.isLt
  rw [getElem!_pos (graph p (apTable s.n)) i.val hi]
  have hj : j.val < (Array.range p.size).size := by rw [Array.size_range]; exact j.isLt
  simp only [graph, Array.getElem_map, Array.getElem_range, filterBits_testBit, Array.size_range,
    getElem!_pos (Array.range p.size) j.val hj,
    getElem!_pos p i.val i.isLt, getElem!_pos p j.val j.isLt, j.isLt, true_and,
    Bool.and_eq_true, bne_iff_ne]
  have hap : (apTable s.n)[p[i.val] &&& p[j.val]]! = isAP s.n (p[i.val] &&& p[j.val]) :=
    coreAPTable_agrees hn (Nat.and_le_left.trans_lt (hp i))
  rw [hap, show j.val < p.size ↔ True from iff_true_intro j.isLt, true_and]
  exact and_congr ⟨fun h he => h (congrArg Fin.val (hu he)), fun h he => h (congrArg (fun k : Fin p.size => p[k]) (Fin.ext he))⟩ Iff.rfl

theorem coreFree_safe {s : CoreSpec} {F : Finset Nat} (hn : s.n = 13 ∨ s.n = 14)
    (hv : Valid s.n F) (hfit : FitsCore s F) {a : Nat} (ha : a ∈ coreFree s) :
    SafeCoreAP s.n F a := by
  obtain ⟨ha, he⟩ := Array.mem_filter.mp ha
  obtain ⟨hb, hap⟩ := (coreAPs_mem hn).mp ha
  rw [Bool.or_eq_true, decide_eq_true_eq] at he
  rcases he with hsmall | hcov
  · exact small_safeCoreAP hn hv hb hap hsmall
  · obtain ⟨d, hd, hsub⟩ := Array.any_eq_true'.mp hcov
    obtain ⟨b, hb, hdb⟩ := core_selected_has_cover hfit hd
    apply covered_safeCoreAP hv hb hap _ (ground_zero hn) (ground_inter hn)
    apply beq_iff_eq.mpr
    rw [← beq_iff_eq.mp hsub, Nat.and_assoc, beq_iff_eq.mp hdb]

theorem coreRequest_has_witness {s : CoreSpec} {F : Finset Nat} (hn : s.n = 13 ∨ s.n = 14)
    (hs : s.mask < 2^(coreList s.n).size) (hv : Valid s.n F) (hm : MaximalValid s.n F)
    (hfit : FitsCore s F) {r : CoreRequest} (hr : r ∈ coreRequests s) :
    ∃ x ∈ F, r.test (apTable s.n) x = true := by
  simp only [coreRequests, Array.mem_append] at hr
  rcases hr with ((hcov | hfree) | hexc) | hpat
  · obtain ⟨d, hd, rfl⟩ := Array.mem_map.mp hcov
    exact core_selected_has_cover hfit hd
  · obtain ⟨d, hd, rfl⟩ := Array.mem_map.mp hfree
    obtain ⟨x, hx, ht⟩ := safeCoreAP_requirement hv hm (coreFree_safe hn hv hfit hd)
    exact ⟨x, hx, by simpa [CoreRequest.test, Bool.or_eq_true, beq_iff_eq] using ht⟩
  · by_cases he : s.isExact = true
    · simp only [he, if_true] at hexc
      obtain ⟨d, hd, rfl⟩ := Array.mem_map.mp hexc
      have ⟨hb, hap⟩ := (coreAPs_mem hn).mp (coreList_mem_ap (excluded_mem_coreList hd))
      have hpos : 0 < d := Nat.pos_of_ne_zero (fun h => by simp [h, ground_zero hn] at hap)
      obtain ⟨x, hx, hh⟩ := uncovered_has_incompatible hv hm ⟨hpos, hb⟩
        (fun x hx => core_excluded_no_cover hfit hn hs he hd hx)
      exact ⟨x, hx, by simp [CoreRequest.test, Nat.and_comm,
        coreAPTable_agrees hn (Nat.and_le_right.trans_lt (hv.1 x hx).2), hh]⟩
    · simp [he] at hexc
  · by_cases hp : s.memberPat ≥ 0
    · simp only [hp, if_true] at hpat
      obtain ⟨j, hj, rfl⟩ := Array.mem_map.mp hpat
      have hj' := Array.mem_range.mp hj
      have he := core_memberPat hfit hp hj'
      have hd : (coreSelected s)[j]! ∈ coreSelected s :=
        Array.mem_iff_getElem.mpr ⟨j, hj', (getElem!_pos (coreSelected s) j hj').symm⟩
      split
      next h => exact ⟨_, he.mp h, by simp [CoreRequest.test]⟩
      next h =>
        obtain ⟨a, ha, hsub⟩ := core_selected_has_cover hfit hd
        have hap := (coreAPs_mem hn).mp (coreList_mem_ap (selected_mem_coreList hs hd))
        have hpos : 0 < (coreSelected s)[j]! :=
          Nat.pos_of_ne_zero (fun hz => by have h := hap.2; simp [hz, ground_zero hn] at h)
        obtain ⟨x, hx, hzero⟩ := missing_coveredAP_has_disjoint hv hm ha hap.2 hsub hpos
          (ground_zero hn) (fun he' => h (he.mpr he')) (ground_inter hn)
        exact ⟨x, hx, by simp [CoreRequest.test, hzero]⟩
    · simp [hp] at hpat

set_option maxHeartbeats 600000 in
theorem coreContext_requirement {s : CoreSpec} {F : Finset Nat} {v : Nat} {p : Array Nat}
    (hn : s.n = 13 ∨ s.n = 14) (hs : s.mask < 2^(coreList s.n).size)
    (hv : Valid s.n F) (hm : MaximalValid s.n F) (hfit : FitsCore s F)
    (hp : F ⊆ p.toList.toFinset) {j : Nat} (hj : j < (coreContext v s p).req.size) :
    ∃ i ∈ decodeMask p.size (coreContext v s p).req[j]!, p[i] ∈ F := by
  let rs := (coreRequests s).map (fun r => filterBits p (r.test (apTable s.n)))
  change j < rs.size at hj
  change ∃ i ∈ decodeMask p.size rs[j]!, p[i] ∈ F
  have he : j < (coreRequests s).size := by simpa only [rs, Array.size_map] using hj
  rw [getElem!_pos rs j hj]
  have hr : rs[j] = filterBits p ((coreRequests s)[j].test (apTable s.n)) := Array.getElem_map ..
  rw [hr]
  exact filterBits_witness hp (coreRequest_has_witness hn hs hv hm hfit (Array.getElem_mem he))

end ErdosReplay
