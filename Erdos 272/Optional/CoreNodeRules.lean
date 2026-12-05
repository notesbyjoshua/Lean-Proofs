import Optional.CoreBranches
import Optional.CoreQuotaBookkeeping
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators

namespace ErdosReplay
open Erdos272

theorem coreLeft_le_remainder {c : Context} {F : Finset Nat} {s : State}
    (hlarge : target c.n ≤ F.card) (hs : CoreTracks c F s) :
    target c.n - count s.h ≤ (F \ stateMasks c.p s.h).card := by
  have hc := Finset.card_sdiff_add_card_eq_card hs.chosen
  have hh := stateMasks_card_le_count c.p s.h
  omega

theorem coreSize_closed {c : Context} {F : Finset Nat} {s : State}
    (hlarge : target c.n ≤ F.card) (hs : CoreTracks c F s)
    (h : count s.v < target c.n - count s.h) : False := by
  have hpool := (Finset.card_le_card hs.remainder).trans (stateMasks_card_le_count c.p s.v)
  exact (not_lt_of_ge ((coreLeft_le_remainder hlarge hs).trans hpool)) h

theorem coreCapacity_closed {c : Context} {F : Finset Nat} {s : State} {q : Quotas}
    (hq : QuotaSound c F s.h q) {m : Nat} (hm : m < c.n) (h : q.budget[m]! < 0) : False := by
  have hq := hq m hm
  omega

theorem coreColor_closed {c : Context} {F : Finset Nat} {s : State} {cs : Array Bits}
    (hg : CoreAdjacency c) (hv : Valid c.n F) (hlarge : target c.n ≤ F.card) (hs : CoreTracks c F s)
    (hc : checkColors c.adj s.v cs = true) (h : cs.size < target c.n - count s.h) : False := by
  obtain ⟨hcover, hcolors⟩ := checkColors_sound hc
  have hrem := packed_coloring_bound cs.toList (validSubset hv Finset.sdiff_subset) hs.remainder
    hcover (fun i j hne hap => (hg i j).mpr ⟨hne, hap⟩) hcolors
  have hleft := coreLeft_le_remainder hlarge hs
  rw [Array.length_toList] at hrem
  omega

theorem CoreTracks.family_subset {c : Context} {F : Finset Nat} {s : State} (hs : CoreTracks c F s) :
    F ⊆ stateMasks c.p s.h ∪ stateMasks c.p s.v := by
  intro a ha
  by_cases h : a ∈ stateMasks c.p s.h
  · exact Finset.mem_union_left _ h
  · exact Finset.mem_union_right _ (hs.remainder (Finset.mem_sdiff.mpr ⟨ha, h⟩))

theorem coreRequirement_closed {c : Context} {F : Finset Nat} {s : State} {req : Bits}
    (hinj : Function.Injective (fun i : Fin c.p.size => c.p[i]))
    (hs : CoreTracks c F s) (hr : ∃ i ∈ decodeMask c.p.size req, c.p[i] ∈ F)
    (h : req &&& (s.h ||| s.v) = 0) : False :=
  packed_requirement_leaf hinj hs.family_subset hr h

theorem coreRequirement_branch {c : Context} {F : Finset Nat} {s : State} {req : Bits}
    {cs : Array Bits} {left : Nat} (hinj : Function.Injective (fun i : Fin c.p.size => c.p[i]))
    (hs : CoreTracks c F s) (hr : ∃ i ∈ decodeMask c.p.size req, c.p[i] ∈ F)
    (h : s.h &&& req = 0) (hb : s.v < 2^c.p.size)
    (hc : checkColors c.adj s.v cs = true) :
    (CoreDecision.branch s (coreChildren cs (s.v &&& req) left false)).Sound c F := by
  obtain ⟨i, hi, hF⟩ := packed_requirement_hits hinj hs.remainder hr h
  have hi' : i ∈ decodeMask c.p.size (s.v &&& (s.v &&& req)) := by
    simpa only [← Nat.and_assoc, Nat.and_self] using hi
  exact ⟨hs, coreChildren_indices_bound (Nat.and_le_left.trans_lt hb),
    i, coreChildren_contains_hit (left := left) hc hi', (Finset.mem_sdiff.mp hF).1⟩

theorem corePivot_hits {c : Context} {F : Finset Nat} {s : State} {j : Fin c.p.size}
    (hg : CoreAdjacency c) (hv : Valid c.n F) (hm : MaximalValid c.n F)
    (hs : CoreTracks c F s) (hj : 0 < c.p[j] ∧ c.p[j] < 2^c.n)
    (h : bit (s.v ||| s.x) j.val = true) :
    ∃ i ∈ decodeMask c.p.size (diff s.v c.adj[j.val]!), c.p[i] ∈ F \ stateMasks c.p s.h := by
  have hj' : j ∈ decodeMask c.p.size (s.v ||| s.x) := by
    simpa [decodeMask, coreBit_eq] using h
  exact packed_pivot_hits j hv hm hj hs.remainder
    (fun h => (hs.compatible j hj' _ h).1 rfl) (fun _ ha => (hs.compatible j hj' _ ha).2)
    (fun i => (hg j i).mp)

theorem corePivot_closed {c : Context} {F : Finset Nat} {s : State} {j : Fin c.p.size}
    (hg : CoreAdjacency c) (hv : Valid c.n F) (hm : MaximalValid c.n F) (hs : CoreTracks c F s)
    (hj : 0 < c.p[j] ∧ c.p[j] < 2^c.n) (h : bit (s.v ||| s.x) j.val = true)
    (he : diff s.v c.adj[j.val]! = 0) : False := by
  obtain ⟨i, hi, _⟩ := corePivot_hits hg hv hm hs hj h
  simp [he, decodeMask] at hi

theorem corePivot_branch {c : Context} {F : Finset Nat} {s : State} {j : Fin c.p.size}
    {cs : Array Bits} {left : Nat} (hg : CoreAdjacency c) (hv : Valid c.n F) (hm : MaximalValid c.n F)
    (hs : CoreTracks c F s) (hj : 0 < c.p[j] ∧ c.p[j] < 2^c.n)
    (h : bit (s.v ||| s.x) j.val = true) (hb : s.v < 2^c.p.size)
    (hc : checkColors c.adj s.v cs = true) :
    (CoreDecision.branch s (coreChildren cs (diff s.v c.adj[j.val]!) left false)).Sound c F := by
  obtain ⟨i, hi, hF⟩ := corePivot_hits hg hv hm hs hj h
  have hiV := Finset.mem_sdiff.mp (decodeMask_diff _ _ _ ▸ hi) |>.1
  have hi' : i ∈ decodeMask c.p.size (s.v &&& diff s.v c.adj[j.val]!) := by
    rw [decodeMask_and]
    exact Finset.mem_inter.mpr ⟨hiV, hi⟩
  exact ⟨hs, coreChildren_indices_bound ((diff_le_left ..).trans_lt hb),
    i, coreChildren_contains_hit (left := left) hc hi', (Finset.mem_sdiff.mp hF).1⟩

theorem coreStandard_branch {c : Context} {F : Finset Nat} {s : State} {cs : Array Bits}
    (hg : CoreAdjacency c) (hv : Valid c.n F) (hlarge : target c.n ≤ F.card)
    (hs : CoreTracks c F s) (hb : s.v < 2^c.p.size)
    (hc : checkColors c.adj s.v cs = true) (hl : 0 < target c.n - count s.h) :
    let left := target c.n - count s.h
    (CoreDecision.branch s (coreChildren cs s.v left true)).Sound c F := by
  classical
  let left := target c.n - count s.h
  let low := cs.toList.take (left - 1)
  let rem := F \ stateMasks c.p s.h
  obtain ⟨hcover, hcolors⟩ := checkColors_sound hc
  have hlarge' := coreLeft_le_remainder hlarge hs
  have hnot : ¬ rem ⊆ stateMasks c.p (colorMask low) := by
    intro hsub
    have hsize := packed_coloring_bound low (validSubset hv Finset.sdiff_subset) hsub
      (by rw [colorMask_fold, Nat.zero_or])
      (fun i j hne ha => (hg i j).mpr ⟨hne, ha⟩) (fun b hb => hcolors b (List.mem_of_mem_take hb))
    have hlen : low.length ≤ left - 1 := by simp [low]
    change rem.card ≤ low.length at hsize
    change left ≤ rem.card at hlarge'
    change 0 < left at hl
    omega
  have hex : ∃ a ∈ rem, a ∉ stateMasks c.p (colorMask low) := by
    by_contra h
    apply hnot
    intro a ha
    by_contra hmem
    exact h ⟨a, ha, hmem⟩
  obtain ⟨a, ha, hna⟩ := hex
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hs.remainder ha)
  obtain ⟨b, hbc, hiB⟩ := mem_decodeColor i.isLt hcover hi
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList.mp hbc)
  have hj' : left ≤ j+1 := by
    apply Nat.le_of_not_gt
    intro ht
    have hlow : cs[j] ∈ low := by
      apply List.mem_take_iff_getElem.mpr
      refine ⟨j, ?_, ?_⟩
      · simp only [Array.length_toList]
        omega
      · simp [Array.getElem_toList]
    apply hna
    exact mem_stateMasks_colorMask.mpr ⟨cs[j], hlow, Finset.mem_image_of_mem _ hiB⟩
  exact ⟨hs, coreChildren_indices_bound hb, i,
    mem_coreChildren.mpr ⟨⟨j, hj⟩, fun _ => hj', (Finset.mem_filter.mp hiB).2,
      (Finset.mem_filter.mp hi).2⟩, (Finset.mem_sdiff.mp ha).1⟩

theorem coreQuotaNeed {c : Context} {F : Finset Nat} {s : State} {q : Quotas}
    (hlarge : target c.n ≤ F.card) (hs : CoreTracks c F s) (hq : QuotaSound c F s.h q)
    {m : Nat} (hm : m < c.n) :
    (((target c.n - count s.h : Nat) : Int) - q.budget[m]!).toNat ≤
      ((F \ stateMasks c.p s.h) ∩ stateMasks c.p q.qual[m]!).card := by
  let R := F \ stateMasks c.p s.h
  let Q := stateMasks c.p q.qual[m]!
  have hsum : (R \ Q).card + (R ∩ Q).card = R.card := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left : R ∩ Q ⊆ R)
    have he : R \ (R ∩ Q) = R \ Q := by
      ext a
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    simpa only [he] using h
  have hQ := hq m hm
  have hleft := coreLeft_le_remainder hlarge hs
  change ((R \ Q).card : Int) ≤ q.budget[m]! at hQ
  change target c.n - count s.h ≤ R.card at hleft
  change _ ≤ (R ∩ Q).card
  omega

theorem packedQualColor_bound {c : Context} {v qual : Bits} {cs : Array Bits} {R : Finset Nat}
    (hinj : Function.Injective (fun i : Fin c.p.size => c.p[i]))
    (hg : CoreAdjacency c) (hv : Valid c.n R)
    (hsub : R ⊆ stateMasks c.p v) (hq : R ⊆ stateMasks c.p qual)
    (hc : checkColors c.adj v cs = true) :
    R.card ≤ (cs.filter fun b => (b &&& qual) != 0).size := by
  obtain ⟨hcover, hcolors⟩ := checkColors_sound hc
  let L := (cs.filter fun b => (b &&& qual) != 0).toList
  have hL : R ⊆ stateMasks c.p (colorMask L) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hsub ha)
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp (hq ha)
    have hij : j = i := hinj he
    subst j
    obtain ⟨b, hb, hib⟩ := mem_decodeColor i.isLt hcover hi
    have hn : b &&& qual ≠ 0 := by
      intro hzero
      have hi' : i ∈ decodeMask c.p.size (b &&& qual) := by
        rw [decodeMask_and]
        exact Finset.mem_inter.mpr ⟨hib, hj⟩
      simp [hzero, decodeMask] at hi'
    have hbL : b ∈ L :=
      Array.mem_toList.mpr (Array.mem_filter.mpr ⟨Array.mem_toList.mp hb, bne_iff_ne.mpr hn⟩)
    exact mem_stateMasks_colorMask.mpr ⟨b, hbL, Finset.mem_image_of_mem _ hib⟩
  have h := packed_coloring_bound L hv hL (by rw [colorMask_fold, Nat.zero_or])
    (fun i j hne hap => (hg i j).mpr ⟨hne, hap⟩) (fun b hb =>
      hcolors b (Array.mem_toList.mpr (Array.mem_filter.mp (Array.mem_toList.mp hb)).1))
  change R.card ≤ ((cs.filter fun b => (b &&& qual) != 0).toList).length at h
  simpa only [Array.length_toList] using h

theorem coreQuota_closed {c : Context} {F : Finset Nat} {s : State} {q : Quotas} {cs : Array Bits}
    (hinj : Function.Injective (fun i : Fin c.p.size => c.p[i])) (hg : CoreAdjacency c)
    (hv : Valid c.n F) (hlarge : target c.n ≤ F.card) (hs : CoreTracks c F s)
    (hq : QuotaSound c F s.h q) (hc : checkColors c.adj s.v cs = true)
    {m : Nat} (hm : m < c.n)
    (h : (cs.filter fun b => (b &&& q.qual[m]!) != 0).size <
      (((target c.n - count s.h : Nat) : Int) - q.budget[m]!).toNat) : False := by
  let R := (F \ stateMasks c.p s.h) ∩ stateMasks c.p q.qual[m]!
  have hsub : R ⊆ stateMasks c.p s.v := Finset.inter_subset_left.trans hs.remainder
  have hv' : Valid c.n R := validSubset hv (Finset.inter_subset_left.trans Finset.sdiff_subset)
  have hc' := packedQualColor_bound hinj hg hv' hsub Finset.inter_subset_right hc
  exact (not_lt_of_ge ((coreQuotaNeed hlarge hs hq hm).trans hc')) h

theorem coreQuota_branch {c : Context} {F : Finset Nat} {s : State} {q : Quotas}
    {cs : Array Bits} {hit : Bits}
    (hinj : Function.Injective (fun i : Fin c.p.size => c.p[i])) (hg : CoreAdjacency c)
    (hv : Valid c.n F) (hlarge : target c.n ≤ F.card) (hs : CoreTracks c F s)
    (hq : QuotaSound c F s.h q) (hc : checkColors c.adj s.v cs = true) (hb : hit < 2^c.p.size)
    {m : Nat} (hm : m < c.n)
    (hcut : (cs.filter fun b => (b &&& diff q.qual[m]! hit) != 0).size <
      (((target c.n - count s.h : Nat) : Int) - q.budget[m]!).toNat) :
    (CoreDecision.branch s (coreChildren cs hit (target c.n - count s.h) false)).Sound c F := by
  classical
  let R := (F \ stateMasks c.p s.h) ∩ stateMasks c.p q.qual[m]!
  have hsub : R ⊆ stateMasks c.p s.v := Finset.inter_subset_left.trans hs.remainder
  have hw : ∃ a ∈ R, a ∈ stateMasks c.p hit := by
    by_contra h
    have hqual : R ⊆ stateMasks c.p (diff q.qual[m]! hit) := by
      rw [stateMasks_diff _ _ hinj]
      intro a ha
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp ha).2, fun hh => h ⟨a, ha, hh⟩⟩
    have hv' : Valid c.n R := validSubset hv (Finset.inter_subset_left.trans Finset.sdiff_subset)
    have hc' := packedQualColor_bound hinj hg hv' hsub hqual hc
    exact (not_lt_of_ge ((coreQuotaNeed hlarge hs hq hm).trans hc')) hcut
  obtain ⟨a, ha, hh⟩ := hw
  have hmem : a ∈ stateMasks c.p (s.v &&& hit) := by
    rw [stateMasks_and _ _ hinj]
    exact Finset.mem_inter.mpr ⟨hsub ha, hh⟩
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hmem
  exact ⟨hs, coreChildren_indices_bound hb, i, coreChildren_contains_hit hc hi,
    (Finset.mem_sdiff.mp (Finset.mem_inter.mp ha).1).1⟩

theorem acceptsCore_bound_of_step {v nodes : Nat} {spec : CoreSpec} {p : Array Nat}
    {tree : String} {c : Context} {F : Finset Nat}
    (hmake : makeCore v spec p = .ok c) (hsize : c.p.size = p.size) (hn : c.n = spec.n)
    (hpool : F ⊆ c.p.toList.toFinset) (hg : CoreAdjacency c) (hv : Valid c.n F)
    (hstep : target c.n ≤ F.card → ∀ s pos d, CoreTracks c F s →
      coreStep c tree.toUTF8 s pos = .ok d → d.Sound c F)
    (haccept : acceptsCore v spec p tree nodes = true) :
    F.card < target spec.n := by
  by_contra! hlarge
  let root : State := ⟨full p.size, 0, 0⟩
  have hroot : CoreTracks c F root := by
    constructor
    · change stateMasks c.p 0 ⊆ F
      simp [stateMasks_zero]
    · change F \ stateMasks c.p 0 ⊆ stateMasks c.p (full p.size)
      rw [← hsize, stateMasks_full_eq_pool]
      exact Finset.sdiff_subset.trans hpool
    · intro i hi a ha
      change a ∈ stateMasks c.p 0 at ha
      simp [stateMasks_zero] at ha
  cases he : replayCore c tree.toUTF8 (target spec.n + 1) root 0 with
  | error msg =>
    change replayCore c tree.toUTF8 (target spec.n + 1) ⟨full p.size, 0, 0⟩ 0 = _ at he
    have hrun : runCore v spec p tree = .error msg := by
      rw [runCore, hmake]
      change (do
        let k ← replayCore c tree.toUTF8 (target spec.n + 1) ⟨full p.size, 0, 0⟩ 0
        ensure (4*k == tree.toUTF8.size) "trailing nodes"
        pure k) = _
      rw [he]
      rfl
    simp [acceptsCore, hrun] at haccept
  | ok next =>
    exact replayCore_sound_of_step hg hv (hstep (hn.symm ▸ hlarge)) _ root 0 next hroot he

private theorem qualifies_fold {p : Array Nat} {a v : Nat} (qual : Nat → Bits)
    (hinj : Function.Injective (fun i : Fin p.size => p[i])) (centers : List Nat)
    (ha : a ∈ stateMasks p v) (hc : ∀ m ∈ centers, a ∈ stateMasks p (qual m)) :
    a ∈ stateMasks p (centers.foldl (fun z m => z &&& qual m) v) := by
  induction centers generalizing v with
  | nil => exact ha
  | cons m rest ih =>
    apply ih
    · rw [stateMasks_and _ _ hinj]
      exact Finset.mem_inter.mpr ⟨ha, hc m (List.mem_cons_self ..)⟩
    · exact fun j hj => hc j (List.mem_cons_of_mem _ hj)

private theorem budget_fold (budget : Nat → Int) (s : List Nat) (z : Int) (hn : s.Nodup) :
    s.foldl (fun z m => z + budget m) z = z + ∑ m ∈ s.toFinset, budget m := by
  induction s generalizing z with
  | nil => simp
  | cons m rest ih =>
    obtain ⟨hm, hr⟩ := List.nodup_cons.mp hn
    rw [List.foldl_cons, ih _ hr, List.toFinset_cons,
      Finset.sum_insert (fun h => hm (List.mem_toFinset.mp h)), add_assoc]

theorem coreWeighted_closed {c : Context} {F : Finset Nat} {s : State} {q : Quotas}
    {cs : Array Bits} {j : Nat}
    (hinj : Function.Injective (fun i : Fin c.p.size => c.p[i])) (hg : CoreAdjacency c)
    (hv : Valid c.n F) (hlarge : target c.n ≤ F.card) (hs : CoreTracks c F s)
    (hq : QuotaSound c F s.h q) (hj : j < 2^c.n)
    (hc : checkColors c.adj ((indices j).foldl (fun z m => z &&& q.qual[m]!) s.v) cs = true)
    (hclose : (cs.size : Int) + (indices j).foldl (fun z m => z + q.budget[m]!) 0 <
      ((target c.n - count s.h : Nat) : Int)) : False := by
  let M := (indices j).toList.toFinset
  let B (m : Nat) := q.budget[m]!.toNat
  have hcenters (m : Nat) (hm : m ∈ M) : m < c.n :=
    indices_bound hj (Array.mem_toList.mp (List.mem_toFinset.mp hm))
  have hb (m : Nat) (hm : m ∈ M) : 0 ≤ q.budget[m]! := by
    have h := hq m (hcenters m hm)
    omega
  have hsum : ((∑ m ∈ M, B m : Nat) : Int) = (∑ m ∈ M, q.budget[m]!) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl (fun m hm => Int.toNat_of_nonneg (hb m hm))
  rw [← Array.foldl_toList, budget_fold _ _ _ (indices_nodup _), zero_add, ← hsum] at hclose
  obtain ⟨hcover, hcolors⟩ := checkColors_sound hc
  have hrem := packed_weighted_leaf_bound (c := c) (n := c.n) (M := M)
    cs.toList (fun m => q.qual[m]!) B (validSubset hv Finset.sdiff_subset)
    (fun m hm => by
      have h := hq m (hcenters m hm)
      rw [← (Int.toNat_of_nonneg (hb m hm) : (B m : Int) = _)] at h
      exact_mod_cast h)
    (fun a ha hQ => by
      rw [← Array.foldl_toList]
      exact qualifies_fold _ hinj _ (hs.remainder ha) (fun m hm => hQ m (List.mem_toFinset.mpr hm)))
    hcover (fun i j hne hap => (hg i j).mpr ⟨hne, hap⟩) hcolors (by
      rw [Array.length_toList]
      exact_mod_cast hclose)
  exact (not_lt_of_ge (coreLeft_le_remainder hlarge hs)) hrem

end ErdosReplay
