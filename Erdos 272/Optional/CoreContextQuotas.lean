import Optional.CoreContext

namespace ErdosReplay
open Erdos272

theorem coreBit_center (x m : Nat) : bit x m = contained (2^m) x := by
  rw [coreBit_eq]
  cases h : x.testBit m
  · simp [contained, Nat.two_pow_and, h, (Nat.two_pow_pos m).ne]
  · simp [contained, Nat.two_pow_and, h]

private theorem pool_member_of_mask {p : Array Nat} {a mask : Nat} (h : a ∈ stateMasks p mask) :
    a ∈ p.toList.toFinset := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
  exact List.mem_toFinset.mpr (Array.getElem_mem_toList i.isLt)

theorem context_base_eq (v : Nat) (s : CoreSpec) (p : Array Nat) :
    stateMasks (coreContext v s p).aps (coreContext v s p).baseAP =
      (coreFree s).toList.toFinset := by
  change stateMasks (coreAPs s.n) (filterBits (coreAPs s.n) (coreFree s).contains) = _
  rw [filterBits_mask]
  ext a
  simp only [Finset.mem_filter, List.mem_toFinset, Array.mem_toList, Array.contains_iff_mem]
  exact ⟨And.right, fun h => ⟨(Array.mem_filter.mp h).1, h⟩⟩

private theorem coreFree_nodup (s : CoreSpec) : (coreFree s).toList.Nodup := by
  rw [coreFree, Array.toList_filter]
  exact (coreAPs_nodup _).filter _

private theorem free_through_card (s : CoreSpec) (m : Nat) :
    (throughCenter m (coreFree s).toList.toFinset).card =
      ((coreFree s).filter fun d => bit d m).size := by
  have he : throughCenter m (coreFree s).toList.toFinset =
      ((coreFree s).filter fun d => bit d m).toList.toFinset := by
    ext a
    simp [throughCenter, coreBit_center]
  rw [he, List.toFinset_card_of_nodup, Array.length_toList]
  rw [Array.toList_filter]
  exact (coreFree_nodup s).filter _

set_option maxHeartbeats 2000000 in
theorem context_static_quotas {v : Nat} {s : CoreSpec} {p : Array Nat}
    {F : Finset Nat} {r : State} (hsetup : CoreSetupFacts s p)
    (hver : v ≠ 2 ∧ v ≠ 3) (hv : Valid s.n F) (hfit : FitsCore s F)
    (hpool : F ⊆ p.toList.toFinset) (hr : CoreTracks (coreContext v s p) F r)
    (hb : r.h < 2^p.size) :
    QuotaSound (coreContext v s p) F r.h (quotas (coreContext v s p) r) := by
  let c := coreContext v s p
  have hbase := context_base_eq v s p
  apply staticQuotas_sound (c := c) hsetup.ground hver hv hr
  · intro d hd
    rw [hbase] at hd
    exact coreFree_safe hsetup.ground hv hfit (Array.mem_toList.mp (List.mem_toFinset.mp hd))
  · intro m hm a ha hQ
    let Q := (Array.range s.n).map (fun m => filterBits p (fun x => !bit x m || (coreFree s).contains x))
    have hh : m < Q.size := by simpa only [Q, Array.size_map, Array.size_range] using hm
    change a ∉ stateMasks p Q[m]! at hQ
    rw [getElem!_pos Q m hh] at hQ
    change a ∉ stateMasks p ((Array.range s.n).map _)[m] at hQ
    rw [Array.getElem_map, Array.getElem_range, filterBits_mask] at hQ
    have ht : ¬ (!bit a m || (coreFree s).contains a) = true :=
      fun h => hQ (Finset.mem_filter.mpr ⟨hpool ha, h⟩)
    rw [Bool.or_eq_true, Bool.not_eq_true', coreBit_center, Array.contains_iff_mem] at ht
    rw [hbase]
    constructor
    · cases he : contained (2^m) a
      · exact False.elim (ht (Or.inl he))
      · rfl
    · exact fun h => ht (Or.inr (Array.mem_toList.mp (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)))
  · intro m hm
    let C := (Array.range s.n).map (fun m => bound s.n m - ((coreFree s).filter fun d => bit d m).size)
    have hh : m < C.size := by simpa only [C, Array.size_map, Array.size_range] using hm
    rw [hbase, free_through_card]
    change (bound s.n m : Int) - ((coreFree s).filter fun d => bit d m).size ≤ (C[m]! : Nat)
    rw [getElem!_pos C m hh]
    have he : C[m]'hh = bound s.n m - ((coreFree s).filter fun d => bit d m).size := by
      simp only [C, Array.getElem_map, Array.getElem_range]
    rw [he, Int.natCast_sub (hsetup.capacity m hm)]
  · intro m _
    exact (staticQuota_used_count (c := c) (m := m) hb hsetup.unique).le

private theorem filterBits_bound (p : Array Nat) (f : Nat → Bool) :
    filterBits p f < 2^p.size := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  apply Bool.eq_false_iff.mpr
  exact fun h => (Nat.not_lt_of_ge hi) ((filterBits_testBit p f i).mp h).1

private theorem context_dynamic_tables {v : Nat} {s : CoreSpec} {p : Array Nat}
    (hv : v = 2 ∨ v = 3) :
    let c := coreContext v s p
    c.through = (Array.range s.n).map (fun m => filterBits c.aps fun x => bit x m) ∧
    c.subAP = p.map (fun x => filterBits c.aps fun d => submask d x) ∧
    c.apPos = c.aps.map (findIndex p) ∧
    c.nonAPThrough = (Array.range s.n).map (fun m => filterBits p fun x => !(apTable s.n)[x]! && bit x m) := by
  rcases hv with h | h <;> simp [coreContext, h]

private theorem context_dynamic_formula {c : Context} {r : State}
    (hd : c.version = 2 ∨ c.version = 3) :
    let q := quotas c r
    q.covered = (indices r.h).foldl (fun z i => z ||| c.subAP[i]!) c.baseAP ∧
    q.qual = c.avoid.map (fun a => a ||| (indices q.covered).foldl (fun z i =>
      match c.apPos[i]! with | some j => add z j | none => z) 0) := by
  rcases hd with h | h <;> simp [quotas, Id.run, h] <;> intros <;> rfl

private theorem covered_bound {v : Nat} {s : CoreSpec} {p : Array Nat} {r : State}
    (hd : v = 2 ∨ v = 3) :
    let c := coreContext v s p
    (quotas c r).covered < 2^c.aps.size := by
  let c := coreContext v s p
  change (quotas c r).covered < _
  rw [(context_dynamic_formula (c := c) (r := r) hd).1, ← Array.foldl_toList]
  apply List.foldlRecOn (motive := fun z => z < 2^c.aps.size) _ _
  · exact filterBits_bound _ _
  · intro z hz i _
    apply Nat.or_lt_two_pow hz
    rw [(context_dynamic_tables (s := s) (p := p) hd).2.1]
    by_cases hi : i < p.size
    · rw [getElem!_pos _ i (by simpa using hi), Array.getElem_map]
      exact filterBits_bound _ _
    · rw [getElem!_neg _ i (by simpa using hi)]
      exact Nat.two_pow_pos _

private theorem context_subAP_mask {v : Nat} {s : CoreSpec} {p : Array Nat}
    (hd : v = 2 ∨ v = 3) (i : Fin p.size) :
    let c := coreContext v s p
    stateMasks c.aps c.subAP[i.val]! = c.aps.toList.toFinset.filter (fun a => contained a p[i] = true) := by
  let c := coreContext v s p
  have hh := (context_dynamic_tables (s := s) (p := p) hd).2.1
  change stateMasks c.aps c.subAP[i.val]! = _
  rw [hh, getElem!_pos _ i.val (by simpa only [Array.size_map] using i.isLt), Array.getElem_map, filterBits_mask]
  rfl

private theorem context_through_mask {v : Nat} {s : CoreSpec} {p : Array Nat}
    (hd : v = 2 ∨ v = 3) {m : Nat} (hm : m < s.n) :
    let c := coreContext v s p
    stateMasks c.aps c.through[m]! = throughCenter m c.aps.toList.toFinset := by
  let c := coreContext v s p
  have he := (context_dynamic_tables (s := s) (p := p) hd).1
  change stateMasks c.aps c.through[m]! = _
  rw [he, getElem!_pos _ m (by simp [hm]), Array.getElem_map, Array.getElem_range, filterBits_mask]
  simp only [throughCenter, coreBit_center]
  rfl

private theorem context_nonAP_count {v : Nat} {s : CoreSpec} {p : Array Nat} {r : State}
    (hd : v = 2 ∨ v = 3) (hs : CoreSetupFacts s p) (hr : r.h < 2^p.size)
    (hp : ∀ a ∈ p.toList.toFinset, a < 2^s.n) {m : Nat} (hm : m < s.n) :
    let c := coreContext v s p
    dynamicNonAPCount c r m = (chargedNonAPs s.n m (stateMasks p r.h)).card := by
  let c := coreContext v s p
  change count (r.h &&& c.nonAPThrough[m]!) = _
  rw [← stateMasks_card_eq_count (Nat.and_le_left.trans_lt hr) hs.unique, stateMasks_and _ _ hs.unique,
    (context_dynamic_tables (s := s) (p := p) hd).2.2.2,
    getElem!_pos _ m (by simp [hm]), Array.getElem_map, Array.getElem_range, filterBits_mask]
  congr 1
  ext a
  simp only [chargedNonAPs, throughCenter, Finset.mem_inter, Finset.mem_filter, coreBit_center,
    Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨ha, hap, hfalse, hcenter⟩
    exact ⟨⟨ha, hcenter⟩, (coreAPTable_agrees hs.ground (hp a hap)).symm.trans hfalse⟩
  · rintro ⟨⟨ha, hc⟩, hn⟩
    have hp' := pool_member_of_mask ha
    exact ⟨ha, hp', (coreAPTable_agrees hs.ground (hp a hp')).trans hn, hc⟩

set_option maxHeartbeats 2000000 in
private theorem context_new_cost_count {v : Nat} {s : CoreSpec} {p : Array Nat} {r : State}
    (hd : v = 2 ∨ v = 3) (i : Fin p.size) {m : Nat} (hm : m < s.n)
    (ha : Function.Injective (fun j : Fin (coreAPs s.n).size => (coreAPs s.n)[j])) :
    let c := coreContext v s p
    let q := quotas c r
    count (diff (c.subAP[i.val]! &&& c.through[m]!) q.covered) =
      (packedNewAPsAt c m i.val \ packedCoveredAt c q m).card := by
  let c := coreContext v s p
  let q := quotas c r
  have hib : c.subAP[i.val]! < 2^c.aps.size := by
    rw [(context_dynamic_tables (s := s) (p := p) hd).2.1,
      getElem!_pos _ i.val (by simpa only [Array.size_map] using i.isLt), Array.getElem_map]
    exact filterBits_bound _ _
  change count (diff (c.subAP[i.val]! &&& c.through[m]!) q.covered) = _
  rw [← stateMasks_card_eq_count ((diff_le_left ..).trans_lt (Nat.and_le_left.trans_lt hib)) ha,
    stateMasks_diff (p := c.aps) _ _ ha, stateMasks_and (p := c.aps) _ _ ha]
  have ht := context_through_mask (p := p) hd hm
  change stateMasks c.aps c.through[m]! = _ at ht
  rw [ht]
  congr 1
  ext a
  simp only [packedNewAPsAt, packedCoveredAt, throughCenter, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_filter]
  have hh : a ∈ stateMasks c.aps c.subAP[i.val]! → a ∈ c.aps.toList.toFinset := pool_member_of_mask
  tauto

private theorem fold_apPos_hit (ls : List Nat) (pos : Nat → Option Nat) (z j : Nat)
    (h : z.testBit j = true ∨ ∃ i ∈ ls, pos i = some j) :
    (ls.foldl (fun z i => match pos i with | some k => add z k | none => z) z).testBit j = true := by
  induction ls generalizing z with
  | nil => simpa using h
  | cons i ls ih =>
    apply ih
    have hkeep : z.testBit j = true →
        (match pos i with | some k => add z k | none => z).testBit j = true := by
      intro hb
      cases hp : pos i <;> simp [add, Nat.testBit_or, hb]
    rcases h with h | ⟨k, hk, h⟩
    · exact Or.inl (hkeep h)
    · rcases List.mem_cons.mp hk with rfl | hk
      · exact Or.inl (by simp [h, add, Nat.shiftLeft_eq, Nat.testBit_or, Nat.testBit_two_pow])
      · exact Or.inr ⟨k, hk, h⟩

private theorem dynamic_qualifies {v : Nat} {s : CoreSpec} {p : Array Nat} {r : State}
    (hd : v = 2 ∨ v = 3)
    {a m : Nat} (ha : a ∈ p.toList.toFinset) (hm : m < s.n) :
    let c := coreContext v s p
    let q := quotas c r
    (bit a m = false ∨ a ∈ stateMasks c.aps q.covered) → a ∈ stateMasks p q.qual[m]! := by
  let c := coreContext v s p
  let q := quotas c r
  let z := (indices q.covered).foldl (fun z i => match c.apPos[i]! with | some j => add z j | none => z) 0
  have he : q.qual[m]! = filterBits p (fun a => !bit a m) ||| z := by
    have hh : q.qual = c.avoid.map (fun a => a ||| z) := (context_dynamic_formula (c := c) (r := r) hd).2
    rw [hh]
    let A := (Array.range s.n).map (fun m => filterBits p (fun a => !bit a m))
    change (A.map (fun a => a ||| z))[m]! = _
    have hsize : m < (A.map (fun a => a ||| z)).size := by
      simpa only [A, Array.size_map, Array.size_range] using hm
    rw [getElem!_pos _ m hsize, Array.getElem_map]
    have ha : m < A.size := by simpa only [A, Array.size_map, Array.size_range] using hm
    have he : A[m]'ha = filterBits p (fun a => !bit a m) := by
      simp only [A, Array.getElem_map, Array.getElem_range]
    rw [he]
  change _ → a ∈ stateMasks p q.qual[m]!
  rw [he, stateMasks_or, Finset.mem_union]
  rintro (h | h)
  · left
    rwa [filterBits_mask, Finset.mem_filter, Bool.not_eq_true', and_iff_right ha]
  · right
    obtain ⟨i, hi, hie⟩ := Finset.mem_image.mp h
    have hai : a ∈ p := Array.mem_toList.mp (List.mem_toFinset.mp ha)
    obtain ⟨j, hj⟩ : ∃ j, findIndex p a = some j := by
      exact ⟨_, Array.findIdx?_eq_some_of_exists ⟨a, hai, by simp⟩⟩
    obtain ⟨hjb, hja, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hj
    apply Finset.mem_image.mpr
    refine ⟨⟨j, hjb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, beq_iff_eq.mp hja⟩
    change z.testBit j = true
    dsimp only [z]
    rw [← Array.foldl_toList]
    apply fold_apPos_hit
    right
    refine ⟨i.val, Array.mem_toList.mpr (mem_indices.mpr (Finset.mem_filter.mp hi).2), ?_⟩
    rw [(context_dynamic_tables (s := s) (p := p) hd).2.2.1,
      getElem!_pos _ i.val (by simpa only [Array.size_map] using i.isLt), Array.getElem_map]
    change findIndex p c.aps[i] = _
    rwa [hie]

private theorem dynamic_subAP_safe {s : CoreSpec} {p : Array Nat} {F : Finset Nat} {v : Nat}
    (hd : v = 2 ∨ v = 3) (hn : s.n = 13 ∨ s.n = 14) (hv : Valid s.n F)
    (i : Fin p.size) (hi : p[i] ∈ F) {d : Nat}
    (he : d ∈ stateMasks (coreContext v s p).aps (coreContext v s p).subAP[i.val]!) :
    SafeCoreAP s.n F d := by
  rw [context_subAP_mask hd i] at he
  obtain ⟨ha, hsub⟩ := Finset.mem_filter.mp he
  exact covered_safeCoreAP hv hi ((coreAPs_mem hn).mp (Array.mem_toList.mp (List.mem_toFinset.mp ha))).2
    hsub (ground_zero hn) (ground_inter hn)

set_option maxHeartbeats 0 in
theorem context_dynamic_quotas {v : Nat} {s : CoreSpec} {p : Array Nat} {F : Finset Nat} {r : State}
    (hd : v = 2 ∨ v = 3) (hs : CoreSetupFacts s p) (hv : Valid s.n F)
    (hfit : FitsCore s F) (hpool : F ⊆ p.toList.toFinset)
    (hp : ∀ a ∈ p.toList.toFinset, a < 2^s.n) (hm : MaximalValid s.n F)
    (ht : CoreTracks (coreContext v s p) F r) (hr : r.h < 2^p.size) :
    let c := coreContext v s p
    let q := quotas c r
    QuotaSound c F r.h q ∧ CostSound c F r.h q ∧
      (v = 3 → ∀ j < c.aps.size, bit q.covered j = true →
        ∃ i ∈ decodeMask c.p.size c.dynReq[j]!, c.p[i] ∈ F) := by
  let c := coreContext v s p
  let q := quotas c r
  have hsub : ∀ i : Fin p.size, p[i] ∈ F → ∀ d ∈ stateMasks c.aps c.subAP[i.val]!, SafeCoreAP s.n F d :=
    fun i hi _ h => dynamic_subAP_safe hd hs.ground hv i hi h
  have hfree : ∀ d ∈ stateMasks c.aps q.covered, SafeCoreAP s.n F d :=
    dynamicQuota_covered_safe hd ht hr (fun d h => by
      rw [context_base_eq] at h
      exact coreFree_safe hs.ground hv hfit (Array.mem_toList.mp (List.mem_toFinset.mp h))) hsub
  have hu : Function.Injective (fun i : Fin c.aps.size => c.aps[i]) :=
    fun i j h => Fin.ext ((coreAPs_nodup s.n).getElem_inj_iff.mp (by simpa using h))
  have hcov : ∀ m < s.n, count (q.covered &&& c.through[m]!) ≤ (packedCoveredAt c q m).card :=
    fun m h => (dynamicQuota_covered_count hu (covered_bound (r := r) hd) (context_through_mask hd h)).le
  have hnon : ∀ m < s.n, dynamicNonAPCount c r m ≤ (chargedNonAPs s.n m (stateMasks p r.h)).card :=
    fun m h => (context_nonAP_count hd hs hr hp h).le
  refine ⟨dynamicQuotas_sound hs.ground hd hv ht hfree ?_ hcov hnon,
    dynamicCosts_sound hs.ground hd hv ht hfree hsub ?_ hcov hnon
      (fun m h i => (context_new_cost_count (r := r) hd i h hu).le), ?_⟩
  · intro m hm a ha hq
    have hap := hpool (Finset.mem_sdiff.mp ha).1
    have hc := dynamic_qualifies (r := r) hd hap hm
    refine ⟨?_, fun h => hq (hc (Or.inr (Finset.mem_filter.mp h).1))⟩
    cases h : bit a m
    · exact False.elim (hq (hc (Or.inl h)))
    · exact (coreBit_center a m).symm ▸ h
  · intro i
    exact coreAPTable_agrees hs.ground (hp _ (List.mem_toFinset.mpr (Array.getElem_mem_toList i.isLt)))
  · intro h3 j hj hbit
    let k : Fin c.aps.size := ⟨j, hj⟩
    have hmem : c.aps[k] ∈ stateMasks c.aps q.covered := Finset.mem_image.mpr
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (coreBit_eq _ _).symm ▸ hbit⟩, rfl⟩
    obtain ⟨x, hx, hx'⟩ := safeCoreAP_requirement hv hm (hfree _ hmem)
    have he : c.dynReq[j]! = filterBits p ((CoreRequest.hitAP c.aps[k]).test (apTable s.n)) := by
      have hsize : j < c.dynReq.size := by simpa [c, coreContext, h3] using hj
      rw [getElem!_pos c.dynReq j hsize]
      simp [c, coreContext, h3, k]
    rw [he]
    exact filterBits_witness hpool ⟨x, hx, by simpa [CoreRequest.test, Bool.or_eq_true, beq_iff_eq] using hx'⟩

private theorem pool_bounds {s : CoreSpec} {p : Array Nat} (hs : CoreSetupFacts s p)
    {a : Nat} (ha : a ∈ p.toList.toFinset) : 0 < a ∧ a < 2^s.n := by
  rw [hs.pool] at ha
  have ha' := Array.mem_toList.mp (List.mem_toFinset.mp ha)
  simp only [coreExpected, Array.mem_filter, Array.mem_range, Nat.shiftLeft_eq, one_mul,
    Bool.and_eq_true, decide_eq_true_eq] at ha'
  refine ⟨?_, ha'.1⟩
  by_contra h
  have he : a = 0 := by omega
  have hz : count 0 = 0 := by native_decide
  have hh := ha'.2.1.1.1
  rw [he, hz] at hh
  omega

set_option maxHeartbeats 0 in
theorem acceptsCore_sound {v nodes : Nat} {s : CoreSpec} {p : Array Nat} {tree : String}
    (h : acceptsCore v s p tree nodes = true)
    {F : Finset Nat} (hv : Valid s.n F) (hm : MaximalValid s.n F) (hn : ¬ Starred s.n F)
    (hfit : FitsCore s F) : F.card < target s.n := by
  have hsetup : checkCoreSetup v s p = true := by
    cases he : checkCoreSetup v s p
    · have hf : runCore v s p tree = .error "invalid core context" := by
        simp only [runCore, makeCore, he, Bool.false_eq_true, if_false]
        rfl
      simp [acceptsCore, hf] at h
    · rfl
  have hs := checkCoreSetup_sound hsetup
  let c := coreContext v s p
  have hh : makeCore v s p = .ok c := by simp [makeCore, hsetup, c]
  have hp : F ⊆ p.toList.toFinset := by
    rw [hs.pool]
    exact expected_contains_family hs.ground hs.mask hv hn hfit
  have hpb : ∀ a ∈ p.toList.toFinset, a < 2^s.n := fun _ ha => (pool_bounds hs ha).2
  have hb (i : Fin p.size) : 0 < p[i] ∧ p[i] < 2^s.n :=
    pool_bounds hs (List.mem_toFinset.mpr (Array.getElem_mem_toList i.isLt))
  have hg := coreContext_adjacency (v := v) hs.ground (fun i => (hb i).2) hs.unique
  have hd (hv' : v = 2 ∨ v = 3) (r : State) (ht : CoreTracks c F r) (hr : r.h < 2^c.p.size) :=
    context_dynamic_quotas hv' hs hv hfit hp hpb hm ht hr
  have hctx : CoreLocalContext c F := by
    refine ⟨hs.unique, hg, hb, ?_, ?_, ?_, ?_⟩
    · exact fun j hj => coreContext_requirement hs.ground hs.mask hv hm hfit hp hj
    · intro r ht hr
      by_cases hv' : v = 2 ∨ v = 3
      · exact (hd hv' r ht hr).1
      · exact context_static_quotas hs ⟨fun h => hv' (Or.inl h), fun h => hv' (Or.inr h)⟩ hv hfit hp ht hr
    · exact fun hv' r ht hr => (hd hv' r ht hr).2.1
    · exact fun h3 r ht hr => (hd (Or.inr h3) r ht hr).2.2 h3
  exact acceptsCore_bound_of_step hh rfl rfl hp hg hv
    (fun hlarge _ _ _ ht hrun => coreStep_sound hctx hv hm hlarge ht hrun) h

structure AcceptedCore where
  version : Nat
  spec : CoreSpec
  pool : Array Nat
  tree : String
  nodes : Nat
  accepted : acceptsCore version spec pool tree nodes = true

theorem acceptedCoreCover_bound {n : Nat} {cases : List AcceptedCore}
    (hn : n = 13 ∨ n = 14)
    (hcheck : checkCoreCover n (cases.map AcceptedCore.spec) = true)
    {F : Finset Nat} (hv : Valid n F) (hm : MaximalValid n F) (hs : ¬ Starred n F)
    (hf : Four n F) : F.card ≤ target n - 1 := by
  apply checkCoreCover_sound hn hcheck _ hv hm hs hf
  intro s hsn hground G hG hmG hsG hfit
  obtain ⟨entry, _, rfl⟩ := List.mem_map.mp hsn
  subst n
  exact Nat.le_sub_one_of_lt (acceptsCore_sound entry.accepted hG hmG hsG hfit)

end ErdosReplay
