import Optional.CoreTraversal

namespace ErdosReplay
open Erdos272

def QuotaSound (c : Context) (F : Finset Nat) (h : Bits) (q : Quotas) : Prop :=
  ∀ m < c.n, (((F \ stateMasks c.p h) \ stateMasks c.p q.qual[m]!).card : Int) ≤ q.budget[m]!

def CostSound (c : Context) (F : Finset Nat) (h : Bits) (q : Quotas) : Prop :=
  ∀ m < c.n, ∀ i : Fin c.p.size, bit c.p[i] m = true → c.p[i] ∈ F \ stateMasks c.p h →
    (dynamicCoreCost c q m i.val : Int) ≤ q.budget[m]!

private theorem trimCoreQuota_tracks {c : Context} {F : Finset Nat} {s : State} {qual : Bits}
    (hunique : Function.Injective (fun i : Fin c.p.size => c.p[i]))
    (hs : CoreTracks c F s)
    (hq : (((F \ stateMasks c.p s.h) \ stateMasks c.p qual).card : Int) ≤ 0) :
    CoreTracks c F (trimCoreQuota s qual) := by
  refine ⟨hs.chosen, packed_zero_quota_prune (s := s) (q := qual) hunique hs.remainder hq, ?_⟩
  intro i hi
  apply hs.compatible i
  change i ∈ decodeMask c.p.size ((s.v &&& qual) ||| (s.x ||| diff s.v qual)) at hi
  rw [decodeMask_or, decodeMask_or, decodeMask_and, decodeMask_diff] at hi
  rw [decodeMask_or]
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hi ⊢
  tauto

theorem prune_tracks {c : Context} {F : Finset Nat} {s : State} {q : Quotas}
    (hunique : Function.Injective (fun i : Fin c.p.size => c.p[i]))
    (hs : CoreTracks c F s) (hq : QuotaSound c F s.h q)
    (hc : c.version = 2 ∨ c.version = 3 → CostSound c F s.h q) :
    (prune c s q).h = s.h ∧ CoreTracks c F (prune c s q) := by
  let P (r : State) := r.h = s.h ∧ CoreTracks c F r
  have stepZero (r : State) (hr : P r) (m : Nat) (hm : m < c.n) :
      P (trimZeroCoreQuota q r m) := by
    unfold trimZeroCoreQuota
    by_cases hz : q.budget[m]! = 0
    · simp only [hz, beq_self_eq_true, if_true]
      refine ⟨hr.1, trimCoreQuota_tracks hunique hr.2 ?_⟩
      simpa only [hr.1, hz] using hq m hm
    · simpa only [beq_iff_eq, hz, if_false] using hr
  have stepCost (hdy : c.version = 2 ∨ c.version = 3) (m : Nat) (hm : m < c.n) (r : State) (hr : P r) (i : Nat) :
      P (trimCoreCost c q m r i) := by
    unfold trimCoreCost
    split
    next ht =>
      let j : Fin c.p.size := ⟨i, ht.1⟩
      have hbit : j ∈ decodeMask c.p.size r.v := by
        simpa [decodeMask, coreBit_eq, j] using ht.2.1
      have hchosen : c.p[j] ∉ stateMasks c.p r.h := by
        intro h
        have hj : j ∈ decodeMask c.p.size (r.v ||| r.x) := by
          rw [decodeMask_or]
          exact Finset.mem_union_left _ hbit
        exact (hr.2.compatible j hj _ h).1 rfl
      have hnot : c.p[j] ∉ F := by
        intro h
        have hmem : c.p[j] ∈ F \ stateMasks c.p s.h :=
          hr.1 ▸ Finset.mem_sdiff.mpr ⟨h, hchosen⟩
        exact (not_lt_of_ge (hc hdy m hm j (by simpa [j, getElem!_pos, ht.1] using ht.2.2.1) hmem)) ht.2.2.2
      exact ⟨hr.1, hr.2.skip j hnot ht.2.1⟩
    next => exact hr
  have stepDyn (hdy : c.version = 2 ∨ c.version = 3) (r : State) (hr : P r) (m : Nat) (hm : m < c.n) :
      P (trimDynamicCoreQuota c q r m) := by
    unfold trimDynamicCoreQuota
    split
    · rw [← Array.foldl_toList]
      exact List.foldlRecOn (motive := P) _ _ hr (fun acc hacc i _ => stepCost hdy m hm acc hacc i)
    · exact hr
  unfold prune
  split
  · exact ⟨rfl, hs⟩
  · have hz : P ((Array.range c.n).foldl (trimZeroCoreQuota q) s) := by
      rw [← Array.foldl_toList]
      exact List.foldlRecOn (motive := P) _ _ ⟨rfl, hs⟩
        (fun acc hacc m hm => stepZero acc hacc m (by simpa only [Array.toList_range, List.mem_range] using hm))
    split
    next hd =>
      have hdy : c.version = 2 ∨ c.version = 3 := by
        simpa only [Bool.or_eq_true, beq_iff_eq] using hd
      rw [← Array.foldl_toList]
      exact List.foldlRecOn (motive := P) _ _ hz
        (fun acc hacc m hm => stepDyn hdy acc hacc m (by simpa only [Array.toList_range, List.mem_range] using hm))
    · exact hz

end ErdosReplay
