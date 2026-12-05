import Optional.CoreTraversal

namespace ErdosReplay
open Erdos272

private theorem bit_fold_add (xs : List Nat) (s i : Nat) :
    (xs.foldl add s).testBit i = true ↔ s.testBit i = true ∨ i ∈ xs := by
  induction xs generalizing s with
  | nil => simp
  | cons k ks ih =>
    simp only [List.foldl_cons, ih, add, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
    tauto

theorem mem_indices {s i : Nat} : i ∈ indices s ↔ s.testBit i = true := by
  simp only [indices]
  split
  next h =>
    rw [Bool.and_eq_true] at h
    have he := beq_iff_eq.mp h.1
    have hp := bit_fold_add (fastIndices s).toList 0 i
    rw [Array.foldl_toList] at hp
    change (pack (fastIndices s)).testBit i = true ↔ _ at hp
    rw [he] at hp
    simpa only [Nat.zero_testBit, Bool.false_eq_true, false_or, Array.mem_toList] using hp.symm
  next =>
    simp only [Array.mem_filter, Array.mem_range]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    apply Nat.lt_of_not_ge
    intro hge
    have hpow : 2 ^ (s.log2 + 1) ≤ 2^i := Nat.pow_le_pow_right (by decide) hge
    have hs : s < 2^i := Nat.lt_log2_self.trans_le hpow
    exact Bool.false_ne_true ((Nat.testBit_lt_two_pow hs).symm.trans h)

private theorem increasingTail_pairwise {k : Nat} {ks : List Nat} (h : increasingTail k ks = true) :
    (k :: ks).Pairwise (· < ·) := by
  induction ks generalizing k with
  | nil => simp
  | cons j js ih =>
    rw [increasingTail, Bool.and_eq_true] at h
    obtain ⟨hk, ht⟩ := h
    have hj := ih ht
    apply List.pairwise_cons.mpr
    refine ⟨fun i hi => ?_, hj⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · exact of_decide_eq_true hk
    · exact (of_decide_eq_true hk).trans ((List.pairwise_cons.mp hj).1 i hi)

theorem indices_nodup (s : Nat) : (indices s).toList.Nodup := by
  simp only [indices]
  split
  next h =>
    rw [Bool.and_eq_true] at h
    have hinc := h.2
    generalize (fastIndices s).toList = xs at *
    cases xs with
    | nil => simp
    | cons k ks =>
      exact (increasingTail_pairwise hinc).imp (fun hlt => Nat.ne_of_lt hlt)
  next =>
    rw [Array.toList_filter, Array.toList_range]
    exact List.nodup_range.filter _

theorem indices_bound {n s i : Nat} (hs : s < 2^n) (hi : i ∈ indices s) : i < n := by
  by_contra h
  have hlt := hs.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h))
  have hbit := mem_indices.mp hi
  simp [Nat.testBit_lt_two_pow hlt] at hbit

theorem count_eq_decodeMask_card {n s : Nat} (hs : s < 2^n) :
    count s = (decodeMask n s).card := by
  let f (i : Fin n) := i.val
  have hi : Function.Injective f := fun _ _ he => Fin.ext he
  have h : (decodeMask n s).image f = (indices s).toList.toFinset := by
    ext i
    simp only [Finset.mem_image, List.mem_toFinset, Array.mem_toList, mem_indices,
      decodeMask, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj, he⟩ => he ▸ hj, fun hbit =>
      ⟨⟨i, indices_bound hs (mem_indices.mpr hbit)⟩, hbit, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ hi, h, List.toFinset_card_of_nodup (indices_nodup s)]
  simp [count]

theorem decodeMask_card_le_count (n s : Nat) : (decodeMask n s).card ≤ count s := by
  let f (i : Fin n) := i.val
  have hi : Function.Injective f := fun _ _ he => Fin.ext he
  have h : (decodeMask n s).image f ⊆ (indices s).toList.toFinset := by
    intro _ h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    exact List.mem_toFinset.mpr (Array.mem_toList.mpr (mem_indices.mpr (Finset.mem_filter.mp hi).2))
  rw [← Finset.card_image_of_injective _ hi]
  exact (Finset.card_le_card h).trans (List.toFinset_card_le _)

theorem stateMasks_card_le_count (p : Array Nat) (s : Nat) : (stateMasks p s).card ≤ count s :=
  Finset.card_image_le.trans (decodeMask_card_le_count p.size s)

theorem stateMasks_card_eq_count {p : Array Nat} {s : Nat} (hs : s < 2^p.size)
    (hinj : Function.Injective (fun i : Fin p.size => p[i])) : (stateMasks p s).card = count s := by
  rw [stateMasks, Finset.card_image_of_injective _ hinj, count_eq_decodeMask_card hs]

theorem stateMasks_diff {p : Array Nat} (a b : Nat)
    (hinj : Function.Injective (fun i : Fin p.size => p[i])) :
    stateMasks p (diff a b) = stateMasks p a \ stateMasks p b := by
  rw [stateMasks, decodeMask_diff, Finset.image_sdiff _ _ hinj]
  rfl

theorem diff_le_left (a b : Nat) : diff a b ≤ a := by
  apply Nat.le_of_testBit
  intro i h
  simp only [diff, Nat.testBit_xor, Nat.testBit_and] at h
  cases he : a.testBit i <;> simp_all

private theorem filterBits_fold (p : Nat → Bool) (xs : Array Nat) (ks : List Nat) (r j : Nat) :
    ((ks.foldl (fun r i => if p xs[i]! then add r i else r) r).testBit j = true) ↔
      r.testBit j = true ∨ j ∈ ks ∧ p xs[j]! = true := by
  induction ks generalizing r with
  | nil => simp
  | cons k ks ih =>
    rw [List.foldl_cons, ih]
    by_cases h : p xs[k]! = true
    · simp only [h, if_true, add, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul,
        Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
      by_cases he : k = j
      · subst k
        simp [h]
      · have hne : j ≠ k := fun h => he h.symm
        simp [he, hne]
    · simp only [h, if_false, List.mem_cons]
      by_cases he : k = j
      · subst k
        simp [h]
      · have hne : j ≠ k := fun h => he h.symm
        simp [hne]

theorem filterBits_testBit (xs : Array Nat) (p : Nat → Bool) (j : Nat) :
    (filterBits xs p).testBit j = true ↔ j < xs.size ∧ p xs[j]! = true := by
  rw [filterBits, ← Array.foldl_toList, filterBits_fold]
  simp

theorem filterBits_mask (xs : Array Nat) (p : Nat → Bool) :
    stateMasks xs (filterBits xs p) = xs.toList.toFinset.filter (fun x => p x = true) := by
  ext x
  simp only [stateMasks, Finset.mem_image, decodeMask, Finset.mem_filter, Finset.mem_univ,
    true_and, filterBits_testBit, List.mem_toFinset, Array.mem_toList, Array.mem_iff_getElem]
  constructor
  · rintro ⟨i, ⟨_, hp⟩, rfl⟩
    exact ⟨⟨i.val, i.isLt, rfl⟩, by simpa only [getElem!_pos xs i.val i.isLt] using hp⟩
  · rintro ⟨⟨i, hi, rfl⟩, hp⟩
    exact ⟨⟨i, hi⟩, ⟨hi, by simpa only [getElem!_pos xs i hi] using hp⟩, rfl⟩

theorem filterBits_witness {p : Array Nat} {F : Finset Nat} {ok : Nat → Bool}
    (hpool : F ⊆ p.toList.toFinset) (h : ∃ a ∈ F, ok a = true) :
    ∃ i ∈ decodeMask p.size (filterBits p ok), p[i] ∈ F := by
  obtain ⟨a, ha, htest⟩ := h
  have ht : a ∈ stateMasks p (filterBits p ok) := by
    rw [filterBits_mask]
    exact Finset.mem_filter.mpr ⟨hpool ha, htest⟩
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
  exact ⟨i, hi, ha⟩

private def checkCorePrimitives (n : Nat) : Bool :=
  let tbl := apLookup n
  (Array.range (2^n)).all fun x =>
    (ap x == apFromTable n tbl x) && (count x == setSize n x)

private theorem corePrimitives_checked {n : Nat} (hn : n = 13 ∨ n = 14) :
    checkCorePrimitives n = true := by
  rcases hn with rfl | rfl <;> native_decide

theorem corePrimitives_agree {n x : Nat} (hn : n = 13 ∨ n = 14) (hx : x < 2^n) :
    ap x = isAP n x ∧ count x = setSize n x := by
  have h := Array.all_eq_true_iff_forall_mem.mp (corePrimitives_checked hn) x (Array.mem_range.mpr hx)
  simpa only [Bool.and_eq_true, beq_iff_eq, apFromTable_eq] using h

theorem coreAPTable_agrees {n x : Nat} (hn : n = 13 ∨ n = 14) (hx : x < 2^n) :
    (apTable n)[x]! = isAP n x := by
  have hbound : x < (apTable n).size := by simpa [apTable, Nat.shiftLeft_eq] using hx
  rw [getElem!_pos (apTable n) x hbound]
  simpa [apTable] using (corePrimitives_agree hn hx).1

end ErdosReplay
