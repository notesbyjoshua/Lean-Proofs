import Optional.CoreBits

namespace ErdosReplay
open Erdos272

def checkCoreAdjacency (c : Context) : Bool :=
  let tbl := apLookup c.n
  let vs := Array.range c.p.size
  vs.all fun i => vs.all fun j =>
    (c.adj[i]!).testBit j == (c.p[i]! != c.p[j]! && apFromTable c.n tbl (c.p[i]! &&& c.p[j]!))

theorem checkCoreAdjacency_sound {c : Context} (h : checkCoreAdjacency c = true) : CoreAdjacency c := by
  intro i j
  have hi := Array.all_eq_true_iff_forall_mem.mp h i.val (Array.mem_range.mpr i.isLt)
  have hj := Array.all_eq_true_iff_forall_mem.mp hi j.val (Array.mem_range.mpr j.isLt)
  rw [beq_iff_eq.mp hj]
  simp only [Bool.and_eq_true, bne_iff_ne, apFromTable_eq, getElem!_pos c.p i.val i.isLt,
    getElem!_pos c.p j.val j.isLt]
  rfl

theorem checkColors_sound {c : Context} {v : Bits} {cs : Array Bits}
    (h : checkColors c.adj v cs = true) :
    cs.toList.foldl (· ||| ·) 0 = v ∧
      ∀ b ∈ cs.toList, ∀ i ∈ decodeMask c.p.size b, ∀ j ∈ decodeMask c.p.size b,
        (c.adj[i.val]!).testBit j.val = false := by
  simp only [checkColors, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨by simpa only [Array.foldl_toList] using h.1.1, ?_⟩
  intro b hb i hi j hj
  have hc := Array.all_eq_true_iff_forall_mem.mp h.2 b (Array.mem_toList.mp hb)
  have hbi := mem_indices.mpr (Finset.mem_filter.mp hi).2
  have he := beq_iff_eq.mp (Array.all_eq_true_iff_forall_mem.mp hc i.val hbi)
  have ht := congrArg (fun a : Nat => a.testBit j.val) he
  simpa only [Nat.testBit_and, (Finset.mem_filter.mp hj).2, Bool.true_and, Nat.zero_testBit] using ht

theorem mem_decodeColor {n b i : Nat} {cs : List Nat} (hi : i < n)
    (hcs : cs.foldl (· ||| ·) 0 = b) :
    (⟨i, hi⟩ : Fin n) ∈ decodeMask n b →
        ∃ c ∈ cs, (⟨i, hi⟩ : Fin n) ∈ decodeMask n c := by
  rw [colorMask_fold, Nat.zero_or] at hcs
  rw [← hcs]
  clear hcs b
  induction cs with
  | nil => simp [colorMask, decodeMask]
  | cons c cs ih =>
    rw [colorMask, decodeMask_or, Finset.mem_union]
    intro h
    rcases h with h | h
    · exact ⟨c, List.mem_cons_self .., h⟩
    · obtain ⟨d, hd, hm⟩ := ih h
      exact ⟨d, List.mem_cons_of_mem _ hd, hm⟩

theorem mem_coreChildren {cs : Array Bits} {hit left k : Nat} {standard : Bool} :
    k ∈ coreChildren cs hit left standard ↔
      ∃ j : Fin cs.size, (standard = true → left ≤ j.val + 1) ∧
        cs[j].testBit k = true ∧ hit.testBit k = true := by
  simp only [coreChildren, List.mem_flatMap, List.mem_filter, Array.toList_reverse, List.mem_reverse,
    Array.toList_range, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, Array.mem_toList, mem_indices, Nat.testBit_and, Bool.and_eq_true]
  constructor
  · rintro ⟨j, ⟨hj, hs⟩, hv, hhit⟩
    exact ⟨⟨j, hj⟩, fun h => hs.resolve_left (by simp [h]), by
      simpa only [getElem!_pos cs j hj] using hv, hhit⟩
  · rintro ⟨j, hs, hv, hhit⟩
    refine ⟨j.val, ⟨j.isLt, ?_⟩, ?_, hhit⟩
    · cases h : standard
      · exact Or.inl rfl
      · exact Or.inr (hs h)
    · simpa only [getElem!_pos cs j.val j.isLt] using hv

theorem coreChildren_indices_bound {cs : Array Bits} {hit left n : Nat} {standard : Bool}
    (hbound : hit < 2^n) : ∀ i ∈ coreChildren cs hit left standard, i < n := by
  intro i hi
  obtain ⟨_, _, _, h⟩ := mem_coreChildren.mp hi
  exact indices_bound hbound (mem_indices.mpr h)

theorem coreChildren_contains_hit {c : Context} {v hit left : Nat} {cs : Array Bits}
    (hcolor : checkColors c.adj v cs = true) {i : Fin c.p.size}
    (hi : i ∈ decodeMask c.p.size (v &&& hit)) :
    i.val ∈ coreChildren cs hit left false := by
  rw [decodeMask_and, Finset.mem_inter] at hi
  have hcover := (checkColors_sound hcolor).1
  obtain ⟨b, hb, hm⟩ := mem_decodeColor i.isLt hcover hi.1
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList.mp hb)
  exact mem_coreChildren.mpr ⟨⟨j, hj⟩, by intro h; contradiction, (Finset.mem_filter.mp hm).2,
    (Finset.mem_filter.mp hi.2).2⟩

end ErdosReplay
