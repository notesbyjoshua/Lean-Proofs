import Optional.Family
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.Finset.Image

namespace Erdos272

def NonemptyAP (A : Finset Nat) : Prop :=
  ∃ start step terms : Nat, 0 < step ∧ 0 < terms ∧
    ∀ x : Nat, x ∈ A ↔ ∃ i < terms, x = start + i * step

def InGround (n : Nat) (A : Finset Nat) : Prop :=
  ∀ x ∈ A, 1 ≤ x ∧ x ≤ n

def SetValid (n : Nat) (F : Finset (Finset Nat)) : Prop :=
  (∀ A ∈ F, InGround n A) ∧
    ∀ A ∈ F, ∀ B ∈ F, A ≠ B → NonemptyAP (A ∩ B)

def SetExactValue (n B : Nat) : Prop :=
  (∃ F : Finset (Finset Nat), SetValid n F ∧ F.card = B) ∧
    ∀ F : Finset (Finset Nat), SetValid n F → F.card ≤ B

def numberedMask (n a : Nat) : Finset Nat :=
  (decodeMask n a).image (fun i => i.val + 1)

theorem mem_numberedMask {n a x : Nat} :
    x ∈ numberedMask n a ↔ (1 ≤ x ∧ x ≤ n) ∧ a.testBit (x - 1) = true := by
  simp only [numberedMask, Finset.mem_image, decodeMask, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨by omega, i.isLt⟩, by simpa using hi⟩
  · rintro ⟨⟨hpos, hn⟩, hbit⟩
    exact ⟨⟨x - 1, by omega⟩, hbit, by simp; omega⟩

theorem numberedMask_inter (n a b : Nat) :
    numberedMask n (a &&& b) = numberedMask n a ∩ numberedMask n b := by
  unfold numberedMask
  rw [decodeMask_and, Finset.image_inter _ _ (fun _ _ h => Fin.ext (Nat.succ.inj h))]

theorem numberedMask_zero (n : Nat) : numberedMask n 0 = ∅ := by
  ext x
  simp [mem_numberedMask]

theorem numberedMask_injective {n a b : Nat} (ha : a < 2^n) (hb : b < 2^n)
    (h : numberedMask n a = numberedMask n b) : a = b := by
  apply decodeMask_inj ha hb
  ext i
  have he := Finset.ext_iff.mp h (i.val + 1)
  simpa [mem_numberedMask, decodeMask, Nat.succ_le_of_lt i.isLt] using he

theorem numberedMask_surjective {n : Nat} {A : Finset Nat} (hA : InGround n A) :
    ∃ a < 2^n, numberedMask n a = A := by
  let S : Finset (Fin n) := Finset.univ.filter fun i => i.val + 1 ∈ A
  obtain ⟨a, ha, he⟩ := decodeMask_surj S
  refine ⟨a, ha, ?_⟩
  unfold numberedMask
  rw [he]
  ext x
  simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi, e⟩ => e ▸ hi, fun hx =>
    have hb := hA x hx
    have he : (x - 1) + 1 = x := by omega
    ⟨⟨x - 1, by omega⟩, by rwa [he], he⟩⟩

private theorem apMask_succ (a d k : Nat) :
    apMask a d (k + 1) = apMask a d k + 2^(a + k*d) := by
  simp [apMask, List.range_succ, List.sum_append]

private theorem apMask_lt_next (a d k : Nat) (hd : 0 < d) :
    apMask a d k < 2^(a + k*d) := by
  induction k with
  | zero => simp [apMask, Nat.two_pow_pos]
  | succ k ih =>
    rw [apMask_succ]
    have h1 : apMask a d k + 2^(a + k*d) < 2^(a + k*d + 1) := by
      rw [pow_succ]; omega
    exact h1.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (by rw [Nat.add_mul]; omega))

private theorem apMask_bit (a d k x : Nat) (hd : 0 < d) :
    (apMask a d k).testBit x = true ↔ ∃ i < k, x = a + i*d := by
  induction k with
  | zero => simp [apMask]
  | succ k ih =>
    rw [apMask_succ, Nat.add_comm (apMask a d k),
      show 2^(a + k*d) + apMask a d k = 2^(a + k*d) ||| apMask a d k by
        simpa only [mul_one] using Nat.two_pow_add_eq_or_of_lt (apMask_lt_next a d k hd) 1]
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (e | ⟨i, hi, e⟩)
      · exact ⟨k, by omega, e.symm⟩
      · exact ⟨i, by omega, e⟩
    · rintro ⟨i, hi, e⟩
      by_cases eq : i = k
      · left; simpa [eq] using e.symm
      · exact Or.inr ⟨i, by omega, e⟩

private theorem apMask_bounded {n a d k : Nat} (hd : 0 < d) (hk : 0 < k)
    (hend : a + (k - 1)*d < n) : apMask a d k < 2^n := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  change a + l*d < n at hend
  rw [apMask_succ]
  have h := apMask_lt_next a d l hd
  have hb : apMask a d l + 2^(a+l*d) < 2^(a+l*d+1) := by
    rw [pow_succ]
    omega
  exact hb.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))

private theorem numbered_apMask {n a d k : Nat} (hd : 0 < d)
    (hend : a + (k - 1)*d < n) (x : Nat) :
    x ∈ numberedMask n (apMask a d k) ↔ ∃ i < k, x = a + 1 + i*d := by
  rw [mem_numberedMask, apMask_bit a d k (x - 1) hd]
  constructor
  · rintro ⟨⟨hx, _⟩, i, hi, e⟩
    exact ⟨i, hi, by omega⟩
  · rintro ⟨i, hi, rfl⟩
    have hmul := Nat.mul_le_mul_right d (show i ≤ k-1 by omega)
    exact ⟨⟨by omega, by omega⟩, i, hi, by omega⟩

private theorem mem_eraseDupsNat {x : Nat} {xs : List Nat} :
    x ∈ xs.eraseDups ↔ x ∈ xs := by
  have h (ys out : List Nat) : x ∈ List.eraseDups.loop ys out ↔ x ∈ ys ∨ x ∈ out := by
    induction ys generalizing out with
    | nil => simp [List.eraseDups.loop]
    | cons y ys ih =>
      simp only [List.eraseDups.loop]
      cases hy : out.elem y
      · simp only [hy, ih, List.mem_cons]
        tauto
      · have hy' : y ∈ out := List.contains_iff_mem.mp hy
        simp only [hy, ih, List.mem_cons]
        constructor
        · exact fun h => Or.elim h (fun hh => Or.inl (Or.inr hh)) Or.inr
        · rintro ((rfl | hm) | hm)
          · exact Or.inr hy'
          · exact Or.inl hm
          · exact Or.inr hm
  simpa [List.eraseDups] using h xs []

private theorem mem_apMasks_iff {n k s : Nat} :
    s ∈ apMasks n k ↔ ∃ a < n, ∃ j < n,
      0 < k ∧ a + (k - 1)*(j+1) < n ∧ s = apMask a (j+1) k := by
  simp only [apMasks, mem_eraseDupsNat, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, j, hj, h⟩
    split at h
    next hh => exact ⟨a, ha, j, hj, hh.1, hh.2, (Option.some.inj h).symm⟩
    next => contradiction
  · rintro ⟨a, ha, j, hj, hk, he, rfl⟩
    exact ⟨a, ha, j, hj, if_pos ⟨hk, he⟩⟩

theorem isAP_iff_nonemptyAP {n s : Nat} (hs : s < 2^n) :
    isAP n s = true ↔ NonemptyAP (numberedMask n s) := by
  constructor
  · intro h
    obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp h)
    obtain ⟨a, _, j, _, hpos, hend, rfl⟩ := mem_apMasks_iff.mp hk
    exact ⟨a+1, j+1, k+1, by omega, hpos, numbered_apMask (by omega) hend⟩
  · rintro ⟨a, d, k, hd, hk, hh⟩
    have hstart := (mem_numberedMask.mp ((hh a).mpr ⟨0, hk, by simp⟩)).1
    have hlast : a + (k-1)*d ≤ n :=
      (mem_numberedMask.mp ((hh _).mpr ⟨k-1, by omega, rfl⟩)).1.2
    let e := if k = 1 then 1 else d
    have he : 0 < e := by
      dsimp only [e]
      split <;> omega
    have hei (i : Nat) (hi : i < k) : i*e = i*d := by
      by_cases h : k = 1
      · have hzero : i = 0 := by omega
        simp [hzero]
      · simp [e, h]
    have hend : a-1 + (k-1)*e < n := by
      rw [hei _ (by omega)]
      omega
    have hkn : k ≤ n := by
      have h := Nat.mul_le_mul_left (k-1) (show 1 ≤ d by omega)
      simp only [Nat.mul_one] at h
      omega
    have hen : e ≤ n := by
      by_cases h : k = 1
      · simp [e, h, hstart.1.trans hstart.2]
      · have hmul := Nat.mul_le_mul_right d (show 1 ≤ k-1 by omega)
        simp only [Nat.one_mul] at hmul
        simp only [e, h, if_false]
        omega
    have hmask : apMask (a-1) (e-1+1) k < 2^n := by
      rw [show e-1+1 = e by omega]
      exact apMask_bounded he hk hend
    have heq : s = apMask (a-1) (e-1+1) k := by
      apply numberedMask_injective hs hmask
      ext x
      rw [hh, show e-1+1 = e by omega, numbered_apMask he hend]
      constructor
      · rintro ⟨i, hi, hx⟩
        exact ⟨i, hi, by rw [hei _ hi]; omega⟩
      · rintro ⟨i, hi, hx⟩
        rw [hei _ hi] at hx
        exact ⟨i, hi, by omega⟩
    apply List.contains_iff_mem.mpr
    apply List.mem_flatMap.mpr
    refine ⟨k-1, List.mem_range.mpr (by omega), ?_⟩
    rw [show k-1+1 = k by omega]
    exact mem_apMasks_iff.mpr ⟨a-1, by omega, e-1, by omega, hk, by simpa only [show e-1+1=e by omega] using hend, heq⟩

theorem isAP_iff_bounded_nonemptyAP {n s : Nat} :
    isAP n s = true ↔ s < 2^n ∧ NonemptyAP (numberedMask n s) := by
  constructor
  · intro h
    obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp h)
    obtain ⟨a, _, j, _, hpos, hend, hm⟩ := mem_apMasks_iff.mp hk
    have hb : s < 2^n := hm.symm ▸ apMask_bounded (Nat.succ_pos j) hpos hend
    exact ⟨hb, (isAP_iff_nonemptyAP hb).mp h⟩
  · exact fun ⟨hb, hap⟩ => (isAP_iff_nonemptyAP hb).mpr hap

def SetValidNonempty (n : Nat) (F : Finset (Finset Nat)) : Prop :=
  SetValid n F ∧ ∀ A ∈ F, A ≠ ∅

def SetExactValueNonempty (n B : Nat) : Prop :=
  (∃ F : Finset (Finset Nat), SetValidNonempty n F ∧ F.card = B) ∧
    ∀ F : Finset (Finset Nat), SetValidNonempty n F → F.card ≤ B

theorem nonemptyAP_ne_empty {A : Finset Nat} (h : NonemptyAP A) : A ≠ ∅ := by
  obtain ⟨a, _, _, _, hk, hh⟩ := h
  have hmem := (hh a).mpr ⟨0, hk, by simp⟩
  exact fun he => by simp [he] at hmem

theorem card_le_one_of_empty_mem {n : Nat} {F : Finset (Finset Nat)}
    (hF : SetValid n F) (h : ∅ ∈ F) : F.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  have eq_empty (A : Finset Nat) (hA : A ∈ F) : A = ∅ := by
    by_contra he
    have hap := hF.2 A hA ∅ h he
    exact nonemptyAP_ne_empty hap (Finset.inter_empty _)
  intro A hA B hB
  exact (eq_empty A hA).trans (eq_empty B hB).symm

theorem setExactValue_iff_nonempty {n B : Nat} (hB : 1 < B) :
    SetExactValue n B ↔ SetExactValueNonempty n B := by
  constructor
  · rintro ⟨⟨F, hF, he⟩, hu⟩
    refine ⟨⟨F, ⟨hF, fun A hA h => ?_⟩, he⟩, fun G hG => hu G hG.1⟩
    have hc := card_le_one_of_empty_mem hF (h ▸ hA)
    omega
  · rintro ⟨⟨F, hF, he⟩, hu⟩
    refine ⟨⟨F, hF.1, he⟩, fun G hG => ?_⟩
    by_cases hg : ∅ ∈ G
    · exact (card_le_one_of_empty_mem hG hg).trans (by omega)
    · exact hu G ⟨hG, fun A hA h => hg (h ▸ hA)⟩

theorem numberedFamily_valid {n : Nat} {F : Finset Nat} (hF : Valid n F) :
    SetValidNonempty n (F.image (numberedMask n)) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro A hA x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hA
    exact (mem_numberedMask.mp hx).1
  · intro A hA B hB hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hB
    rw [← numberedMask_inter]
    exact (isAP_iff_nonemptyAP (Nat.and_le_left.trans_lt (hF.1 a ha).2)).mp
      (hF.2 a ha b hb (fun he => hne (congrArg (numberedMask n) he)))
  · intro A hA h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hA
    have he := numberedMask_injective (hF.1 a ha).2 (Nat.two_pow_pos n)
      (h.trans (numberedMask_zero n).symm)
    exact (hF.1 a ha).1.ne' he

theorem numberedFamily_card {n : Nat} {F : Finset Nat} (hF : Valid n F) :
    (F.image (numberedMask n)).card = F.card :=
  Finset.card_image_of_injOn (fun a ha b hb e => numberedMask_injective (hF.1 a ha).2 (hF.1 b hb).2 e)

theorem maskFamily_exists {n : Nat} {G : Finset (Finset Nat)} (hG : SetValidNonempty n G) :
    ∃ F : Finset Nat, Valid n F ∧ F.image (numberedMask n) = G := by
  let F := (Finset.range (2^n)).filter fun a => numberedMask n a ∈ G
  have hmem (a : Nat) : a ∈ F ↔ a < 2^n ∧ numberedMask n a ∈ G := by simp [F]
  refine ⟨F, ⟨?_, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨hb, ha⟩ := (hmem a).mp ha
    exact ⟨Nat.pos_of_ne_zero (fun he => hG.2 _ ha (he ▸ numberedMask_zero n)), hb⟩
  · intro a ha b hb hn
    obtain ⟨ha', ha⟩ := (hmem a).mp ha
    obtain ⟨hb', hb⟩ := (hmem b).mp hb
    apply (isAP_iff_nonemptyAP (Nat.and_le_left.trans_lt ha')).mpr
    rw [numberedMask_inter]
    exact hG.1.2 _ ha _ hb (fun he => hn (numberedMask_injective ha' hb' he))
  · ext A
    constructor
    · intro h
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
      exact ((hmem a).mp ha).2
    · intro h
      obtain ⟨a, ha, he⟩ := numberedMask_surjective (hG.1.1 A h)
      exact Finset.mem_image.mpr ⟨a, (hmem a).mpr ⟨ha, he.symm ▸ h⟩, he⟩

theorem setExactValueNonempty_iff_masks {n B : Nat} :
    SetExactValueNonempty n B ↔
      (∃ F : Finset Nat, Valid n F ∧ F.card = B) ∧
      (∀ F : Finset Nat, Valid n F → F.card ≤ B) := by
  constructor
  · rintro ⟨⟨G, hG, hcard⟩, hu⟩
    obtain ⟨F, hF, he⟩ := maskFamily_exists hG
    refine ⟨⟨F, hF, ?_⟩, fun K hK => ?_⟩
    · rw [← numberedFamily_card hF, he, hcard]
    · simpa only [numberedFamily_card hK] using hu _ (numberedFamily_valid hK)
  · rintro ⟨⟨F, hF, hcard⟩, hu⟩
    refine ⟨⟨_, numberedFamily_valid hF, (numberedFamily_card hF).trans hcard⟩, fun G hG => ?_⟩
    obtain ⟨K, hK, he⟩ := maskFamily_exists hG
    rw [← he, numberedFamily_card hK]
    exact hu K hK


end Erdos272

#print axioms Erdos272.isAP_iff_bounded_nonemptyAP
#print axioms Erdos272.setExactValueNonempty_iff_masks
#print axioms Erdos272.setExactValue_iff_nonempty
