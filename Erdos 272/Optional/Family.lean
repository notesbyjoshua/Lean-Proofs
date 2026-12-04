import Optional.Masks
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

namespace Erdos272

/-- Exact finite set-family formulation; intersections must be nonempty APs. -/
def Valid (n : Nat) (F : Finset Nat) : Prop :=
  (∀ a ∈ F, 0 < a ∧ a < 2 ^ n) ∧
  (∀ a ∈ F, ∀ b ∈ F, a ≠ b → isAP n (a &&& b) = true)

def Starred (n : Nat) (F : Finset Nat) : Prop :=
  ∃ i : Fin n, ∀ a ∈ F, contained (2 ^ i.val) a = true

theorem independentCover_bound {n : Nat} (F : Finset Nat) (hv : Valid n F)
    (C : List (List Nat))
    (hcover : ∀ a ∈ F, ∃ i : Fin C.length, a ∈ (C.get i).toFinset)
    (hind : ∀ i : Fin C.length, ∀ a ∈ (C.get i).toFinset,
      ∀ b ∈ (C.get i).toFinset, a ≠ b → isAP n (a &&& b) = false) :
    F.card ≤ C.length := by
  classical
  let f : {a // a ∈ F} → Fin C.length := fun a =>
    Classical.choose (hcover a.val a.property)
  have hm (a : {a // a ∈ F}) : a.val ∈ (C.get (f a)).toFinset :=
    Classical.choose_spec (hcover a.val a.property)
  have hi : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    by_contra hne
    have hb := hm b
    rw [← hab] at hb
    have hf := hind (f a) a.val (hm a) b.val hb hne
    have ht := hv.2 a.val a.property b.val b.property hne
    rw [ht] at hf
    contradiction
  simpa using Fintype.card_le_of_injective f hi

def decodeMask (n a : Nat) : Finset (Fin n) :=
  Finset.univ.filter fun i => a.testBit i.val = true

theorem decodeMask_and (n a b : Nat) :
    decodeMask n (a &&& b) = decodeMask n a ∩ decodeMask n b := by
  ext i
  simp [decodeMask, Nat.testBit_and]

theorem decodeMask_inj {n a b : Nat} (ha : a < 2^n) (hb : b < 2^n)
    (he : decodeMask n a = decodeMask n b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have hm := Finset.ext_iff.mp he ⟨i, hi⟩
    simpa [decodeMask] using hm
  · have hp : 2^n ≤ 2^i := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi)
    rw [Nat.testBit_lt_two_pow (ha.trans_le hp), Nat.testBit_lt_two_pow (hb.trans_le hp)]

theorem decodeMask_surj {n : Nat} (S : Finset (Fin n)) : ∃ a < 2^n, decodeMask n a = S := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨0, Nat.two_pow_pos _, by ext i; simp [decodeMask]⟩
  | @insert i S _ ih =>
    obtain ⟨a, ha, he⟩ := ih
    refine ⟨a ||| 2^i.val, Nat.or_lt_two_pow ha (Nat.pow_lt_pow_right (by decide) i.isLt), ?_⟩
    ext j
    rw [← he]
    simp only [decodeMask, Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_or,
      Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, Finset.mem_insert]
    rw [or_comm]
    exact or_congr ⟨fun h => (Fin.ext h).symm, fun h => congrArg Fin.val h.symm⟩ Iff.rfl

end Erdos272
