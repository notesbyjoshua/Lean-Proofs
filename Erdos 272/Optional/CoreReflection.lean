import ErdosReplay.Finite
import Optional.CoreRules

namespace ErdosReplay
open Erdos272

private def checkReflection (n : Nat) : Bool :=
  let table := apLookup n
  let seven := apMasks n 7
  (List.range (2^n)).all fun x =>
    let y := reflected n x
    decide (y < 2^n) &&
    (apFromTable n table y == apFromTable n table x) &&
    (seven.contains y == seven.contains x) &&
    (List.finRange n).all (fun i => y.testBit i.val == x.testBit i.rev.val)

private theorem checkedReflection {n : Nat} (hn : n = 13 ∨ n = 14) :
    checkReflection n = true := by
  rcases hn with rfl | rfl <;> native_decide

private theorem reflection_properties {n a : Nat} (hn : n = 13 ∨ n = 14) (ha : a < 2^n) :
    reflected n a < 2^n ∧ isAP n (reflected n a) = isAP n a ∧
    (reflected n a ∈ apMasks n 7 ↔ a ∈ apMasks n 7) ∧
    ∀ i : Fin n, (reflected n a).testBit i.val = a.testBit i.rev.val := by
  have hc := checkedReflection hn
  unfold checkReflection at hc
  have h := List.all_eq_true.mp hc a (List.mem_range.mpr ha)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, apFromTable_eq,
    List.all_eq_true, List.mem_finRange, true_implies] at h
  obtain ⟨⟨⟨hbound, hap⟩, hseven⟩, hbit⟩ := h
  exact ⟨hbound, hap, by simp only [← List.contains_iff_mem, hseven], hbit⟩

theorem reflected_involutive {n a : Nat} (hn : n = 13 ∨ n = 14) (ha : a < 2^n) :
    reflected n (reflected n a) = a := by
  have h := reflection_properties hn ha
  have hh := reflection_properties hn h.1
  apply decodeMask_inj hh.1 ha
  ext i
  simp only [decodeMask, Finset.mem_filter, Finset.mem_univ, true_and, hh.2.2.2 i,
    h.2.2.2 i.rev, Fin.rev_rev]

theorem reflected_and {n a b : Nat} (hn : n = 13 ∨ n = 14) (ha : a < 2^n) (hb : b < 2^n) :
    reflected n (a &&& b) = reflected n a &&& reflected n b := by
  have h := reflection_properties hn (Nat.and_le_left.trans_lt ha : a &&& b < 2^n)
  have hA := reflection_properties hn ha
  have hB := reflection_properties hn hb
  apply decodeMask_inj h.1 (Nat.and_le_left.trans_lt hA.1)
  ext i
  simp only [decodeMask, Finset.mem_filter, Finset.mem_univ, true_and, h.2.2.2 i,
    Nat.testBit_and, hA.2.2.2 i, hB.2.2.2 i]

theorem valid_reflected {n : Nat} {F : Finset Nat} (hn : n = 13 ∨ n = 14)
    (hv : Valid n F) : Valid n (F.image (reflected n)) := by
  constructor
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hpos, hlt⟩ := hv.1 a ha
    have hbound := (reflection_properties hn hlt).1
    refine ⟨Nat.pos_of_ne_zero (fun hz => hpos.ne' ?_), hbound⟩
    rw [← reflected_involutive hn hlt, hz]
    rcases hn with rfl | rfl <;> native_decide
  · intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    have ha' := (hv.1 a ha).2
    have hb' := (hv.1 b hb).2
    rw [← reflected_and hn ha' hb', (reflection_properties hn (Nat.and_le_left.trans_lt ha')).2.1]
    exact hv.2 a ha b hb (fun h => hxy (congrArg (reflected n) h))

theorem reflected_card {n : Nat} {F : Finset Nat} (hn : n = 13 ∨ n = 14)
    (hv : Valid n F) : (F.image (reflected n)).card = F.card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb he
  rw [← reflected_involutive hn (hv.1 a ha).2, ← reflected_involutive hn (hv.1 b hb).2, he]

theorem reflected_maximal {n : Nat} {F : Finset Nat} (hn : n = 13 ∨ n = 14)
    (hv : Valid n F) (hm : MaximalValid n F) : MaximalValid n (F.image (reflected n)) := by
  intro G hg hsub
  have hr : F ⊆ G.image (reflected n) := by
    intro a ha
    exact Finset.mem_image.mpr ⟨reflected n a, hsub (Finset.mem_image_of_mem _ ha),
      reflected_involutive hn (hv.1 a ha).2⟩
  have he := hm _ (valid_reflected hn hg) hr
  apply Finset.Subset.antisymm _ hsub
  intro a ha
  have ha' : reflected n a ∈ F := he ▸ Finset.mem_image_of_mem _ ha
  exact Finset.mem_image.mpr ⟨_, ha', reflected_involutive hn (hg.1 a ha).2⟩

theorem reflected_nonstarred {n : Nat} {F : Finset Nat} (hn : n = 13 ∨ n = 14)
    (hv : Valid n F) (hs : ¬ Starred n F) : ¬ Starred n (F.image (reflected n)) := by
  rintro ⟨i, hi⟩
  apply hs
  refine ⟨i.rev, fun a ha => ?_⟩
  have hbit (x : Nat) (j : Fin n) : contained (2^j.val) x = x.testBit j.val := by
    cases hb : x.testBit j.val <;> simp [contained, Nat.two_pow_and, hb, Nat.ne_of_lt (Nat.two_pow_pos j.val)]
  rw [hbit, ← (reflection_properties hn (hv.1 a ha).2).2.2.2 i, ← hbit]
  exact hi _ (Finset.mem_image_of_mem _ ha)

theorem covered7_reflected {n : Nat} {F : Finset Nat} (hn : n = 13 ∨ n = 14)
    (hv : Valid n F) :
    covered7 n (F.image (reflected n)) = (covered7 n F).image (reflected n) := by
  have bounds {x : Nat} (hx : x ∈ (apMasks n 7).toFinset) : x < 2^n := by
    rcases hn with rfl | rfl
    · exact (show ∀ x ∈ (apMasks 13 7).toFinset, x < 2^13 by native_decide) x hx
    · exact (show ∀ x ∈ (apMasks 14 7).toFinset, x < 2^14 by native_decide) x hx
  ext x
  constructor
  · intro hx
    obtain ⟨hx7, a, ha, hxa⟩ := Finset.mem_filter.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    have hx' := bounds hx7
    have hb' := (hv.1 b hb).2
    refine Finset.mem_image.mpr ⟨reflected n x, Finset.mem_filter.mpr ⟨?_, b, hb, ?_⟩,
      reflected_involutive hn hx'⟩
    · exact List.mem_toFinset.mpr ((reflection_properties hn hx').2.2.1.mpr (List.mem_toFinset.mp hx7))
    · apply beq_iff_eq.mpr
      rw [← reflected_involutive hn hb', ← reflected_and hn hx' (reflection_properties hn hb').1,
        beq_iff_eq.mp hxa]
  · intro hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ha7, b, hb, hab⟩ := Finset.mem_filter.mp ha
    have ha' := bounds ha7
    refine Finset.mem_filter.mpr ⟨?_, reflected n b, Finset.mem_image_of_mem _ hb, ?_⟩
    · exact List.mem_toFinset.mpr ((reflection_properties hn ha').2.2.1.mpr (List.mem_toFinset.mp ha7))
    · apply beq_iff_eq.mpr
      rw [← reflected_and hn ha' (hv.1 b hb).2, beq_iff_eq.mp hab]

end ErdosReplay
