import Optional.PackedCoreState

namespace ErdosReplay
open Erdos272

theorem coreBit_eq (b i : Nat) : bit b i = b.testBit i := by
  simp only [bit, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow, bne_iff_ne]
  cases h : b.testBit i <;> simp [h, (Nat.two_pow_pos i).ne']

theorem del_eq_diff (b i : Nat) : del b i = diff b (add 0 i) := by
  simp [del, diff, add]

theorem decodeMask_del {n : Nat} (b : Nat) (i : Fin n) :
    decodeMask n (del b i.val) = (decodeMask n b).erase i := by
  rw [del_eq_diff, decodeMask_diff, decodeMask_add]
  ext j
  simp [decodeMask, and_comm]

def CoreAdjacency (c : Context) : Prop :=
  ∀ i j : Fin c.p.size, (c.adj[i.val]!).testBit j.val = true ↔
    c.p[i] ≠ c.p[j] ∧ isAP c.n (c.p[i] &&& c.p[j]) = true

structure CoreTracks (c : Context) (F : Finset Nat) (s : State) : Prop where
  chosen : stateMasks c.p s.h ⊆ F
  remainder : F \ stateMasks c.p s.h ⊆ stateMasks c.p s.v
  compatible : ∀ i ∈ decodeMask c.p.size (s.v ||| s.x),
    ∀ a ∈ stateMasks c.p s.h, c.p[i] ≠ a ∧ isAP c.n (c.p[i] &&& a) = true

theorem CoreTracks.select {c : Context} {F : Finset Nat} {s : State} (t : CoreTracks c F s)
    (hg : CoreAdjacency c) (hv : Valid c.n F) (k : Fin c.p.size) (hk : c.p[k] ∈ F) :
    CoreTracks c F (coreChild c s k.val) := by
  constructor
  · change stateMasks c.p (add s.h k.val) ⊆ F
    rw [stateMasks_add]
    exact Finset.insert_subset_iff.mpr ⟨hk, t.chosen⟩
  · exact packed_branch_preserves k hv hk t.remainder (fun i hne hap => (hg k i).mpr ⟨hne.symm, hap⟩)
  · intro i hi a ha
    change i ∈ decodeMask c.p.size ((s.v &&& c.adj[k.val]!) ||| (s.x &&& c.adj[k.val]!)) at hi
    rw [← Nat.and_distrib_right, decodeMask_and, Finset.mem_inter] at hi
    change a ∈ stateMasks c.p (add s.h k.val) at ha
    rw [stateMasks_add, Finset.mem_insert] at ha
    rcases ha with rfl | ha
    · obtain ⟨hne, hap⟩ := (hg k i).mp (Finset.mem_filter.mp hi.2).2
      exact ⟨hne.symm, by rwa [Nat.and_comm]⟩
    · exact t.compatible i hi.1 a ha

theorem CoreTracks.skip {c : Context} {F : Finset Nat} {s : State} (t : CoreTracks c F s)
    (k : Fin c.p.size) (hk : c.p[k] ∉ F) (hbit : bit s.v k.val = true) :
    CoreTracks c F (coreSkip s k.val) := by
  have hkv : k ∈ decodeMask c.p.size s.v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (coreBit_eq _ _).symm ▸ hbit⟩
  refine ⟨t.chosen, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp (t.remainder ha)
    have hne : i ≠ k := by
      intro h
      subst i
      exact hk (he.symm ▸ (Finset.mem_sdiff.mp ha).1)
    apply Finset.mem_image.mpr
    refine ⟨i, ?_, he⟩
    change i ∈ decodeMask c.p.size (del s.v k.val)
    rw [decodeMask_del, Finset.mem_erase]
    exact ⟨hne, hi⟩
  · intro i hi
    change i ∈ decodeMask c.p.size (del s.v k.val ||| add s.x k.val) at hi
    rw [decodeMask_or, decodeMask_del, decodeMask_add, Finset.mem_union, Finset.mem_erase, Finset.mem_insert] at hi
    apply t.compatible i
    rw [decodeMask_or, Finset.mem_union]
    rcases hi with ⟨_, h⟩ | rfl | h
    · exact Or.inl h
    · exact Or.inl hkv
    · exact Or.inr h

theorem walkCoreChildren_sound {c : Context} {F : Finset Nat}
    {visit : State → Nat → Except String Nat}
    (hg : CoreAdjacency c) (hv : Valid c.n F)
    (hvisit : ∀ s pos next, visit s pos = .ok next → CoreTracks c F s → False)
    (ks : List Nat) (s : State) (pos next : Nat)
    (hindices : ∀ k ∈ ks, k < c.p.size)
    (hhit : ∃ i : Fin c.p.size, i.val ∈ ks ∧ c.p[i] ∈ F)
    (hs : CoreTracks c F s) (hcheck : walkCoreChildren c visit ks s pos = .ok next) : False := by
  induction ks generalizing s pos with
  | nil => simp at hhit
  | cons k ks ih =>
    have hk : k < c.p.size := hindices k (List.mem_cons_self ..)
    let i : Fin c.p.size := ⟨k, hk⟩
    by_cases hb : bit s.v k = true
    · cases he : visit (coreChild c s k) pos with
      | error msg =>
        simp only [walkCoreChildren, ensure, hb, if_true, he] at hcheck
        contradiction
      | ok j =>
        by_cases hm : c.p[i] ∈ F
        · exact hvisit _ _ _ he (hs.select hg hv i hm)
        · apply ih (coreSkip s k) j
          · exact fun x hx => hindices x (List.mem_cons_of_mem _ hx)
          · obtain ⟨x, hx, hxF⟩ := hhit
            rcases List.mem_cons.mp hx with heq | hr
            · exact (hm (by simpa only [show x = i from Fin.ext heq] using hxF)).elim
            · exact ⟨x, hr, hxF⟩
          · exact hs.skip i hm hb
          · simpa [walkCoreChildren, ensure, hb, he] using hcheck
    · simp only [walkCoreChildren, ensure, hb, if_false] at hcheck
      contradiction

def CoreDecision.Sound (c : Context) (F : Finset Nat) : CoreDecision → Prop
  | .closed => False
  | .branch r children =>
    CoreTracks c F r ∧ (∀ k ∈ children, k < c.p.size) ∧
      ∃ i : Fin c.p.size, i.val ∈ children ∧ c.p[i] ∈ F

theorem replayCore_sound_of_step {c : Context} {F : Finset Nat} {data : ByteArray}
    (hg : CoreAdjacency c) (hv : Valid c.n F)
    (hstep : ∀ s pos d, CoreTracks c F s → coreStep c data s pos = .ok d → d.Sound c F)
    (fuel : Nat) (s : State) (pos next : Nat)
    (hs : CoreTracks c F s) (hcheck : replayCore c data fuel s pos = .ok next) : False := by
  induction fuel generalizing s pos next with
  | zero => simp [replayCore] at hcheck
  | succ fuel ih =>
    cases hnode : coreStep c data s pos with
    | error msg =>
      simp only [replayCore, hnode] at hcheck
      contradiction
    | ok d =>
      have h := hstep s pos d hs hnode
      cases d with
      | closed => exact h
      | branch r ks =>
        obtain ⟨hr, hk, hh⟩ := h
        apply walkCoreChildren_sound hg hv (fun s p n hrun ht => ih s p n ht hrun)
          ks r (pos + 1) next hk hh hr
        simpa only [replayCore, hnode] using hcheck

end ErdosReplay
