import Optional.CorePruning
import Optional.CoreBits

namespace ErdosReplay
open Erdos272

def throughCenter (m : Nat) (D : Finset Nat) : Finset Nat :=
  D.filter (fun a => contained (2^m) a = true)

private def checkSmallCoreAP (n : Nat) : Bool :=
  let apb := apLookup n
  let ap := apFromTable n apb
  let masks := Array.range (2^n)
  masks.all fun d =>
    !(ap d && decide (count d ≤ 3)) ||
      (decide (0 < d) && masks.all fun x => x &&& d == 0 || ap (x &&& d))

private theorem smallCoreAP_checked {n : Nat} (hn : n = 13 ∨ n = 14) :
    checkSmallCoreAP n = true := by
  rcases hn with rfl | rfl <;> native_decide

theorem small_safeCoreAP {n d : Nat} {F : Finset Nat} (hn : n = 13 ∨ n = 14)
    (hv : Valid n F) (hd : d < 2^n) (hap : isAP n d = true) (hsmall : count d ≤ 3) :
    SafeCoreAP n F d := by
  have h := Array.all_eq_true_iff_forall_mem.mp (smallCoreAP_checked hn) d (Array.mem_range.mpr hd)
  have he : (apFromTable n (apLookup n) d && decide (count d ≤ 3)) = true := by
    simp [apFromTable_eq, hap, hsmall]
  rw [he, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨⟨h.1, hd⟩, hap, fun x hx => ?_⟩
  have hi := Array.all_eq_true_iff_forall_mem.mp h.2 x (Array.mem_range.mpr (hv.1 x hx).2)
  simpa only [Bool.or_eq_true, beq_iff_eq, apFromTable_eq] using hi

theorem centered_quota_bookkeeping {n m : Nat} {F H D Q used : Finset Nat}
    {C : StarBridge.Partition} (hcheck : StarBridge.partitionOK n m C = true)
    (hv : Valid n F) (hD : ∀ d ∈ D, contained (2^m) d = true ∧ SafeCoreAP n F d)
    (hused : used ⊆ H) (hu : used ⊆ throughCenter m F \ D)
    (hr : (F \ H) \ Q ⊆ throughCenter m F \ D)
    (hinter : ∀ a b, isAP n a = true → isAP n b = true → a &&& b = 0 ∨ isAP n (a &&& b) = true) :
    ((((F \ H) \ Q).card : Nat) : Int) ≤ (bound n m : Int) - D.card - used.card := by
  have hvU := centered_union_safeAP_valid hv hD hinter
  have hcap := centered_capacity_sdiff hvU (fun d hd => (hD d hd).1) hcheck
  change (throughCenter m F \ D).card + D.card ≤ _ at hcap
  have hdis : Disjoint used ((F \ H) \ Q) := by
    refine Finset.disjoint_left.mpr (fun a ha hb => ?_)
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hb).1).2 (hused ha)
  have hcard := Finset.card_le_card (Finset.union_subset hu hr)
  rw [Finset.card_union_of_disjoint hdis] at hcard
  unfold bound
  omega

theorem staticCoreQuota_bookkeeping {n m : Nat} {F H D Q : Finset Nat}
    {C : StarBridge.Partition} (hcheck : StarBridge.partitionOK n m C = true)
    (hv : Valid n F) (hh : H ⊆ F)
    (hD : ∀ d ∈ D, contained (2^m) d = true ∧ SafeCoreAP n F d)
    (hQ : ∀ a ∈ F, a ∉ Q → contained (2^m) a = true ∧ a ∉ D)
    (hinter : ∀ a b, isAP n a = true → isAP n b = true → a &&& b = 0 ∨ isAP n (a &&& b) = true) :
    (((F \ H) \ Q).card : Int) ≤ (bound n m : Int) - D.card - (H \ Q).card := by
  have hsub (A : Finset Nat) (hAF : A ⊆ F) : A \ Q ⊆ throughCenter m F \ D := by
    intro a ha
    obtain ⟨haA, haQ⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨hcenter, hnon⟩ := hQ a (hAF haA) haQ
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hAF haA, hcenter⟩, hnon⟩
  exact centered_quota_bookkeeping hcheck hv hD Finset.sdiff_subset (hsub H hh)
    (hsub (F \ H) Finset.sdiff_subset) hinter

def chargedNonAPs (n m : Nat) (H : Finset Nat) : Finset Nat :=
  (throughCenter m H).filter (fun a => isAP n a = false)

theorem dynamicCoreQuota_bookkeeping {n m : Nat} {F H D Q : Finset Nat}
    {C : StarBridge.Partition} (hcheck : StarBridge.partitionOK n m C = true)
    (hv : Valid n F) (hh : H ⊆ F)
    (hD : ∀ d ∈ D, contained (2^m) d = true ∧ SafeCoreAP n F d)
    (hQ : ∀ a ∈ F \ H, a ∉ Q → contained (2^m) a = true ∧ a ∉ D)
    (hinter : ∀ a b, isAP n a = true → isAP n b = true → a &&& b = 0 ∨ isAP n (a &&& b) = true) :
    (((F \ H) \ Q).card : Int) ≤ (bound n m : Int) - D.card - (chargedNonAPs n m H).card := by
  apply centered_quota_bookkeeping hcheck hv hD _ _ _ hinter
  · exact Finset.Subset.trans (Finset.filter_subset ..) (Finset.filter_subset ..)
  · intro a ha
    obtain ⟨haH, hcenter⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp ha).1
    have hnon := (Finset.mem_filter.mp ha).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hh haH, hcenter⟩, fun hd => ?_⟩
    exact Bool.false_ne_true (hnon.symm.trans (hD a hd).2.2.1)
  · intro a ha
    obtain ⟨haR, haQ⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨hc, hd⟩ := hQ a haR haQ
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mp haR |>.1, hc⟩, hd⟩

theorem dynamicCoreCost_bookkeeping {n m x : Nat} {F H covered newly : Finset Nat}
    {C : StarBridge.Partition} (hcheck : StarBridge.partitionOK n m C = true) (hv : Valid n F)
    (hh : H ⊆ F) (hx : x ∈ F \ H) (hxm : contained (2^m) x = true)
    (hAP : ∀ d ∈ covered ∪ newly, contained (2^m) d = true ∧ SafeCoreAP n F d)
    (hinter : ∀ a b, isAP n a = true → isAP n b = true →
      a &&& b = 0 ∨ isAP n (a &&& b) = true) :
    ((((newly \ covered).card + (if isAP n x then 0 else 1)) : Nat) : Int) ≤
      (bound n m : Int) - covered.card - (chargedNonAPs n m H).card := by
  let N := chargedNonAPs n m H
  let A : Finset Nat := if isAP n x then ∅ else {x}
  have hN (a : Nat) (ha : a ∈ N) :
      a ∈ F ∧ contained (2^m) a = true ∧ isAP n a = false := by
    obtain ⟨haH, haM⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp ha).1
    exact ⟨hh haH, haM, (Finset.mem_filter.mp ha).2⟩
  have hcost := packed_safe_cost hcheck hv (nonAP := N) (added := A) hAP (fun a ha => by
    rcases Finset.mem_union.mp ha with hn | ha
    · exact hN a hn
    · cases hp : isAP n x with
      | true => simp [A, hp] at ha
      | false =>
        have he : a = x := by simpa [A, hp] using ha
        subst a
        exact ⟨(Finset.mem_sdiff.mp hx).1, hxm, hp⟩) hinter
  have hnot : x ∉ N := fun ha =>
    (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
  have hcard : (A \ N).card = if isAP n x then 0 else 1 := by
    cases hp : isAP n x with
    | true => simp [A, hp]
    | false =>
      have he : ({x} : Finset Nat) \ N = {x} := by ext a; simp [hnot]; aesop
      simp [A, hp, he]
  exact hcard ▸ hcost

private theorem quotaPartition {n m : Nat} (hn : n = 13 ∨ n = 14) (hm : m < n) :
    ∃ C : StarBridge.Partition, StarBridge.partitionOK n m C = true := by
  rcases hn with rfl | rfl
  · exact ⟨_, StarBridge.partitions13_ok ⟨m, hm⟩⟩
  · exact ⟨_, StarBridge.partitions14_ok ⟨m, hm⟩⟩

private theorem quotaAPIntersection {n : Nat} (hn : n = 13 ∨ n = 14) :
    ∀ a b, isAP n a = true → isAP n b = true → a &&& b = 0 ∨ isAP n (a &&& b) = true := by
  rcases hn with rfl | rfl
  · exact apIntersection13
  · exact apIntersection14

def packedCoveredAt (c : Context) (q : Quotas) (m : Nat) : Finset Nat :=
  throughCenter m (stateMasks c.aps q.covered)

def packedNewAPsAt (c : Context) (m i : Nat) : Finset Nat :=
  throughCenter m (stateMasks c.aps c.subAP[i]!)

def dynamicNonAPCount (c : Context) (s : State) (m : Nat) : Nat :=
  count (s.h &&& c.nonAPThrough[m]!)

private theorem staticQuotas_formula {c : Context} {s : State} {m : Nat}
    (hv : c.version ≠ 2 ∧ c.version ≠ 3) (hm : m < c.n) :
    (quotas c s).qual = c.qual ∧ (quotas c s).covered = c.baseAP ∧
      (quotas c s).budget[m]! = (c.capacity[m]! : Int) - count (diff s.h c.qual[m]!) := by
  simp [quotas, Id.run, hv.1, hv.2, getElem!_pos, hm]

private theorem dynamicQuotas_formula {c : Context} {s : State} {m : Nat}
    (hv : c.version = 2 ∨ c.version = 3) (hm : m < c.n) :
    let q := quotas c s
    q.budget[m]! = (bound c.n m : Int) - count (q.covered &&& c.through[m]!) - dynamicNonAPCount c s m := by
  rcases hv with he | he <;> simp [quotas, Id.run, he, getElem!_pos, hm, dynamicNonAPCount]

theorem staticQuotas_sound {c : Context} {F : Finset Nat} {s : State}
    (hn : c.n = 13 ∨ c.n = 14) (hver : c.version ≠ 2 ∧ c.version ≠ 3)
    (hv : Valid c.n F) (hs : CoreTracks c F s)
    (hfree : ∀ d ∈ stateMasks c.aps c.baseAP, SafeCoreAP c.n F d)
    (henc : ∀ m < c.n, ∀ a ∈ F, a ∉ stateMasks c.p c.qual[m]! →
      contained (2^m) a = true ∧ a ∉ throughCenter m (stateMasks c.aps c.baseAP))
    (hcap : ∀ m < c.n, (bound c.n m : Int) - (throughCenter m (stateMasks c.aps c.baseAP)).card ≤ c.capacity[m]!)
    (hcount : ∀ m < c.n, count (diff s.h c.qual[m]!) ≤ (stateMasks c.p s.h \ stateMasks c.p c.qual[m]!).card) :
    QuotaSound c F s.h (quotas c s) := by
  intro m hm
  obtain ⟨C, hcheck⟩ := quotaPartition hn hm
  obtain ⟨hq, _, he⟩ := staticQuotas_formula (s := s) hver hm
  rw [hq, he]
  have h := staticCoreQuota_bookkeeping hcheck hv hs.chosen
    (fun d hd => ⟨(Finset.mem_filter.mp hd).2, hfree d (Finset.mem_filter.mp hd).1⟩)
    (henc m hm) (quotaAPIntersection hn)
  have h' := hcap m hm
  have hc := hcount m hm
  unfold throughCenter at h'
  omega

theorem dynamicQuotas_sound {c : Context} {F : Finset Nat} {s : State}
    (hn : c.n = 13 ∨ c.n = 14) (hver : c.version = 2 ∨ c.version = 3)
    (hv : Valid c.n F) (hs : CoreTracks c F s)
    (hfree : ∀ d ∈ stateMasks c.aps (quotas c s).covered, SafeCoreAP c.n F d)
    (henc : ∀ m < c.n, ∀ a ∈ F \ stateMasks c.p s.h, a ∉ stateMasks c.p (quotas c s).qual[m]! →
      contained (2^m) a = true ∧ a ∉ packedCoveredAt c (quotas c s) m)
    (hcount : ∀ m < c.n, count ((quotas c s).covered &&& c.through[m]!) ≤ (packedCoveredAt c (quotas c s) m).card)
    (hnon : ∀ m < c.n, dynamicNonAPCount c s m ≤ (chargedNonAPs c.n m (stateMasks c.p s.h)).card) :
    QuotaSound c F s.h (quotas c s) := by
  intro m hm
  obtain ⟨C, hcheck⟩ := quotaPartition hn hm
  rw [dynamicQuotas_formula (s := s) hver hm]
  have h := dynamicCoreQuota_bookkeeping hcheck hv hs.chosen
    (fun d hd => ⟨(Finset.mem_filter.mp hd).2, hfree d (Finset.mem_filter.mp hd).1⟩)
    (henc m hm) (quotaAPIntersection hn)
  have hc := hcount m hm
  have hz := hnon m hm
  unfold packedCoveredAt throughCenter at hc
  omega

theorem dynamicCosts_sound {c : Context} {F : Finset Nat} {s : State}
    (hn : c.n = 13 ∨ c.n = 14) (hver : c.version = 2 ∨ c.version = 3)
    (hv : Valid c.n F) (hs : CoreTracks c F s)
    (hfree : ∀ d ∈ stateMasks c.aps (quotas c s).covered, SafeCoreAP c.n F d)
    (hnew : ∀ i : Fin c.p.size, c.p[i] ∈ F → ∀ d ∈ stateMasks c.aps c.subAP[i.val]!, SafeCoreAP c.n F d)
    (hap : ∀ i : Fin c.p.size, c.apb[c.p[i]]! = isAP c.n c.p[i])
    (hcount : ∀ m < c.n, count ((quotas c s).covered &&& c.through[m]!) ≤ (packedCoveredAt c (quotas c s) m).card)
    (hnon : ∀ m < c.n, dynamicNonAPCount c s m ≤ (chargedNonAPs c.n m (stateMasks c.p s.h)).card)
    (hcost : ∀ m < c.n, ∀ i : Fin c.p.size,
      count (diff (c.subAP[i.val]! &&& c.through[m]!) (quotas c s).covered) ≤
        (packedNewAPsAt c m i.val \ packedCoveredAt c (quotas c s) m).card) :
    CostSound c F s.h (quotas c s) := by
  intro m hm i hi hiF
  obtain ⟨C, hcheck⟩ := quotaPartition hn hm
  have hxm : contained (2^m) c.p[i] = true := by
    rw [coreBit_eq] at hi
    change c.p[i.val].testBit m = true at hi
    simp [contained, Nat.two_pow_and, hi]
  have hD : ∀ d ∈ packedCoveredAt c (quotas c s) m ∪ packedNewAPsAt c m i.val,
      contained (2^m) d = true ∧ SafeCoreAP c.n F d := by
    intro d hd
    rcases Finset.mem_union.mp hd with h | h
    · exact ⟨(Finset.mem_filter.mp h).2, hfree _ (Finset.mem_filter.mp h).1⟩
    · exact ⟨(Finset.mem_filter.mp h).2, hnew i (Finset.mem_sdiff.mp hiF).1 _ (Finset.mem_filter.mp h).1⟩
  have hb := dynamicCoreCost_bookkeeping hcheck hv hs.chosen hiF hxm hD (quotaAPIntersection hn)
  rw [dynamicQuotas_formula (s := s) hver hm]
  unfold dynamicCoreCost
  have hpc : c.p[i.val]! = c.p[i] := getElem!_pos ..
  rw [hpc, hap i]
  have h' := hcost m hm i
  have hc := hcount m hm
  have hz := hnon m hm
  omega

theorem staticQuota_used_count {c : Context} {s : State} {m : Nat}
    (hb : s.h < 2^c.p.size) (hp : Function.Injective (fun i : Fin c.p.size => c.p[i])) :
    count (diff s.h c.qual[m]!) = (stateMasks c.p s.h \ stateMasks c.p c.qual[m]!).card := by
  rw [← stateMasks_diff _ _ hp, stateMasks_card_eq_count ((diff_le_left ..).trans_lt hb) hp]

theorem dynamicQuota_covered_count {c : Context} {q : Quotas} {m : Nat}
    (ha : Function.Injective (fun i : Fin c.aps.size => c.aps[i]))
    (hb : q.covered < 2^c.aps.size)
    (ht : stateMasks c.aps c.through[m]! = throughCenter m c.aps.toList.toFinset) :
    count (q.covered &&& c.through[m]!) = (packedCoveredAt c q m).card := by
  rw [← stateMasks_card_eq_count (Nat.and_le_left.trans_lt hb) ha, stateMasks_and _ _ ha, ht]
  congr 1
  ext a
  have hs : stateMasks c.aps q.covered ⊆ c.aps.toList.toFinset := by
    rw [← stateMasks_full_eq_pool, stateMasks_full]
    exact Finset.image_subset_image (Finset.subset_univ _)
  simp only [packedCoveredAt, throughCenter, Finset.mem_inter, Finset.mem_filter]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hs h.1, h.2⟩⟩

private theorem mem_foldCovered {c : Context} {xs : List Nat} {base d : Nat}
    (h : d ∈ stateMasks c.aps (xs.foldl (fun z i => z ||| c.subAP[i]!) base)) :
    d ∈ stateMasks c.aps base ∨ ∃ i ∈ xs, d ∈ stateMasks c.aps c.subAP[i]! := by
  induction xs generalizing base with
  | nil => simpa using h
  | cons x xs ih =>
    rcases ih h with hb | ⟨j, hj, hd⟩
    · rw [stateMasks_or, Finset.mem_union] at hb
      exact hb.elim Or.inl (fun h => Or.inr ⟨x, List.mem_cons_self .., h⟩)
    · exact Or.inr ⟨j, List.mem_cons_of_mem _ hj, hd⟩

theorem dynamicQuota_covered_safe {c : Context} {F : Finset Nat} {s : State}
    (hv : c.version = 2 ∨ c.version = 3)
    (hs : CoreTracks c F s) (hb : s.h < 2^c.p.size)
    (hbase : ∀ d ∈ stateMasks c.aps c.baseAP, SafeCoreAP c.n F d)
    (hsub : ∀ i : Fin c.p.size, c.p[i] ∈ F →
      ∀ d ∈ stateMasks c.aps c.subAP[i.val]!, SafeCoreAP c.n F d) :
    ∀ d ∈ stateMasks c.aps (quotas c s).covered, SafeCoreAP c.n F d := by
  intro d hd
  have he : (quotas c s).covered = (indices s.h).foldl (fun z i => z ||| c.subAP[i]!) c.baseAP := by
    rcases hv with he | he <;> simp [quotas, Id.run, he]
  rw [he, ← Array.foldl_toList] at hd
  rcases mem_foldCovered hd with hd | ⟨i, hi, hd⟩
  · exact hbase _ hd
  · have hi' := Array.mem_toList.mp hi
    let j : Fin c.p.size := ⟨i, indices_bound hb hi'⟩
    have hmem : j ∈ decodeMask c.p.size s.h :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_indices.mp hi'⟩
    exact hsub j (hs.chosen (Finset.mem_image_of_mem _ hmem)) _ hd

end ErdosReplay
