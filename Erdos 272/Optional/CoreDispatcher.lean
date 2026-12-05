import Optional.CoreNodeRules

namespace ErdosReplay
open Erdos272

private theorem guard_ok {α : Type} {b : Bool} {msg : String} {r : Except String α} {out : α} :
    (do ensure b msg; r) = .ok out ↔ b = true ∧ r = .ok out := by
  cases b <;> simp [ensure]
  all_goals first | rfl | exact fun h => Except.noConfusion h

private theorem ok_bind {α β : Type} (a : α) (f : α → Except String β) :
    (Except.ok a >>= f) = f a := rfl

private theorem fail_bind {α β : Type} (msg : String) (f : α → Except String β) :
    (Except.error msg >>= f) = Except.error msg := rfl

structure CoreLocalContext (c : Context) (F : Finset Nat) : Prop where
  unique : Function.Injective (fun i : Fin c.p.size => c.p[i])
  adjacency : CoreAdjacency c
  bounded : ∀ i : Fin c.p.size, 0 < c.p[i] ∧ c.p[i] < 2^c.n
  requirement : ∀ j < c.req.size, ∃ i ∈ decodeMask c.p.size c.req[j]!, c.p[i] ∈ F
  quota : ∀ s, CoreTracks c F s → s.h < 2^c.p.size → QuotaSound c F s.h (quotas c s)
  cost : c.version = 2 ∨ c.version = 3 → ∀ s, CoreTracks c F s → s.h < 2^c.p.size →
    CostSound c F s.h (quotas c s)
  dynamic : c.version = 3 → ∀ s, CoreTracks c F s → s.h < 2^c.p.size →
    ∀ j < c.aps.size, bit (quotas c s).covered j = true →
      ∃ i ∈ decodeMask c.p.size c.dynReq[j]!, c.p[i] ∈ F

set_option maxHeartbeats 0 in
theorem coreStepAfterPrune_sound {c : Context} {F : Finset Nat} {s : State} {q : Quotas}
    {t : CoreTag} {jj : Int} {d : CoreDecision}
    (ctx : CoreLocalContext c F) (hv : Valid c.n F) (hm : MaximalValid c.n F)
    (hlarge : target c.n ≤ F.card) (hs : CoreTracks c F s) (hq : QuotaSound c F s.h q)
    (hdyn : c.version = 3 → ∀ j < c.aps.size, bit q.covered j = true →
      ∃ i ∈ decodeMask c.p.size c.dynReq[j]!, c.p[i] ∈ F)
    (hb : s.v < 2^c.p.size) (hl : 0 < target c.n - count s.h)
    (h : coreStepAfterPrune c s q t jj (target c.n - count s.h) = .ok d) :
    d.Sound c F := by
  cases t <;> simp only [coreStepAfterPrune, guard_ok, Pure.pure, Except.pure, Except.ok.injEq,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  case capacity => contradiction
  case size =>
    obtain ⟨he, rfl⟩ := h
    exact coreSize_closed hlarge hs he
  case requirement =>
    obtain ⟨⟨⟨_, hj⟩, hz⟩, rfl⟩ := h
    exact coreRequirement_closed ctx.unique hs (ctx.requirement _ hj) hz
  case pivot =>
    obtain ⟨⟨⟨⟨_, hj⟩, hb⟩, hz⟩, rfl⟩ := h
    exact corePivot_closed (j := ⟨jj.toNat, hj⟩) ctx.adjacency hv hm hs (ctx.bounded _) hb hz
  case dynamic =>
    obtain ⟨⟨⟨⟨hv, _, hj⟩, hb⟩, hz⟩, rfl⟩ := h
    exact coreRequirement_closed ctx.unique hs (hdyn hv _ hj hb) hz
  case weighted =>
    obtain ⟨⟨⟨_, _, hj⟩, _⟩, ⟨hc, he⟩, rfl⟩ := h
    have hj' : jj.toNat < 2^c.n := by simpa only [Nat.shiftLeft_eq, one_mul] using hj
    exact coreWeighted_closed ctx.unique ctx.adjacency hv hlarge hs hq hj' hc he
  case color =>
    obtain ⟨⟨hc, he⟩, rfl⟩ := h
    exact coreColor_closed ctx.adjacency hv hlarge hs hc he
  case quota =>
    obtain ⟨⟨⟨hc, _, hj⟩, he⟩, rfl⟩ := h
    exact coreQuota_closed ctx.unique ctx.adjacency hv hlarge hs hq hc hj he
  case branchRequirement =>
    obtain ⟨⟨⟨⟨hc, _, hj⟩, hh⟩, _⟩, rfl⟩ := h
    exact coreRequirement_branch ctx.unique hs (ctx.requirement _ hj) hh hb hc
  case branchPivot =>
    obtain ⟨⟨⟨⟨hc, _, hj⟩, hh⟩, _⟩, rfl⟩ := h
    exact corePivot_branch (j := ⟨jj.toNat, hj⟩) ctx.adjacency hv hm hs (ctx.bounded _) hh hb hc
  case branchQuota =>
    obtain ⟨⟨hc, _, hj⟩, h⟩ := h
    cases hit : qHit (coreColors c (target c.n - count s.h) s.v) q.qual[jj.toNat]!
      (coreNeed (target c.n - count s.h) q jj.toNat) with
    | error msg =>
      rw [hit, fail_bind] at h
      contradiction
    | ok hits =>
      rw [hit, ok_bind, guard_ok] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Pure.pure, Except.pure, Except.ok.injEq] at h
      obtain ⟨⟨⟨hcut, hb⟩, _⟩, rfl⟩ := h
      exact coreQuota_branch ctx.unique ctx.adjacency hv hlarge hs hq hc hb hj hcut
  case branchDynamic =>
    obtain ⟨⟨⟨⟨⟨⟨hc, hv⟩, _, hj⟩, hbit⟩, hh⟩, _⟩, rfl⟩ := h
    exact coreRequirement_branch ctx.unique hs (hdyn hv _ hj hbit) hh hb hc
  case branchStandard =>
    obtain ⟨hc, rfl⟩ := h
    exact coreStandard_branch ctx.adjacency hv hlarge hs hb hc hl

set_option maxHeartbeats 0 in
theorem coreStep_sound {c : Context} {F : Finset Nat} {data : ByteArray} {s : State} {pos : Nat}
    {d : CoreDecision} (ctx : CoreLocalContext c F) (hv : Valid c.n F) (hm : MaximalValid c.n F)
    (hlarge : target c.n ≤ F.card) (hs : CoreTracks c F s)
    (h : coreStep c data s pos = .ok d) : d.Sound c F := by
  cases hr : readNode data pos with
  | error msg =>
    simp only [coreStep, hr, fail_bind] at h
    contradiction
  | ok pair =>
    obtain ⟨tag, jj⟩ := pair
    cases ht : coreTag tag with
    | error msg =>
      simp only [coreStep, hr, ht, ok_bind, fail_bind] at h
      contradiction
    | ok rule =>
      simp only [coreStep, hr, ht, ok_bind, guard_ok, decide_eq_true_eq] at h
      obtain ⟨⟨hl, hbd⟩, h⟩ := h
      have hq := ctx.quota s hs hbd
      by_cases he : rule = .capacity
      · simp only [he, if_true, guard_ok, Bool.and_eq_true, decide_eq_true_eq,
          Pure.pure, Except.pure, Except.ok.injEq] at h
        exact (coreCapacity_closed hq h.1.2.2.1 h.1.2.2.2).elim
      · have hpost : (do
            ensure (decide ((prune c s (quotas c s)).v < 2^c.p.size)) "invalid residual state"
            coreStepAfterPrune c (prune c s (quotas c s)) (quotas c s) rule jj
              (target c.n - count s.h)) = .ok d := by
          simp only [he, if_false] at h
          split at h <;> simp only [guard_ok, ok_bind, Pure.pure, Except.pure] at h
          · exact guard_ok.mpr h.2
          · exact guard_ok.mpr h
        obtain ⟨hb, hpost⟩ := guard_ok.mp hpost
        rw [decide_eq_true_eq] at hb
        obtain ⟨heq, hs'⟩ := prune_tracks ctx.unique hs hq (fun hdy => ctx.cost hdy s hs hbd)
        exact coreStepAfterPrune_sound ctx hv hm hlarge hs' (heq ▸ hq)
          (fun h3 j hj hbit => ctx.dynamic h3 s hs hbd j hj hbit) hb
          (heq ▸ hl) (by simpa only [heq] using hpost)

end ErdosReplay
