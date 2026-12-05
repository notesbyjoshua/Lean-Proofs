import Optional.CoreRules
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

namespace Erdos272

def coreCandidatePool (n : Nat) (covered uncovered present absent : Finset Nat) : Finset Nat :=
  (Finset.range (2^n)).filter fun x =>
    2 ≤ setSize n x ∧
    (∀ c ∈ covered, x &&& c = 0 ∨ isAP n (x &&& c) = true) ∧
    (∀ c ∈ uncovered, contained c x = false) ∧
    (∀ c ∈ present, x = c ∨ isAP n (x &&& c) = true) ∧
    x ∉ absent

theorem family_subset_coreCandidatePool {n : Nat} {F covered uncovered present absent : Finset Nat}
    (hv : Valid n F) (htwo : MinTwo n F)
    (hcovered : ∀ c ∈ covered, isAP n c = true ∧ ∃ b ∈ F, contained c b = true)
    (huncovered : ∀ c ∈ uncovered, ∀ x ∈ F, contained c x = false)
    (hpresent : present ⊆ F) (habsent : Disjoint F absent)
    (hinter : ∀ a b, isAP n a = true → isAP n b = true →
      a &&& b = 0 ∨ isAP n (a &&& b) = true) :
    F ⊆ coreCandidatePool n covered uncovered present absent := by
  intro x hx
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hv.1 x hx).2, htwo x hx, ?_, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨hap, b, hb, hsub⟩ := hcovered c hc
    exact compatible_with_covered_core hv hx hb hap hsub hinter
  · exact fun c hc => huncovered c hc x hx
  · intro c hc
    by_cases he : x = c
    · exact Or.inl he
    · exact Or.inr (hv.2 x hx c (hpresent hc) he)
  · exact fun ha => (Finset.disjoint_left.mp habsent) hx ha

theorem uncovered_has_incompatible {n c : Nat} {F : Finset Nat}
    (hv : Valid n F) (hm : MaximalValid n F) (hc : 0 < c ∧ c < 2^n)
    (h : ∀ x ∈ F, contained c x = false) :
    ∃ x ∈ F, isAP n (c &&& x) = false := by
  apply incompatible_of_not_mem hv hm hc
  intro hcF
  simpa [contained] using h c hcF

theorem missing_coveredAP_has_disjoint {n a c : Nat} {F : Finset Nat}
    (hv : Valid n F) (hm : MaximalValid n F) (ha : a ∈ F)
    (hc : isAP n c = true) (hcov : contained c a = true) (hp : 0 < c)
    (hz : isAP n 0 = false) (hmiss : c ∉ F)
    (hinter : ∀ x y, isAP n x = true → isAP n y = true →
      x &&& y = 0 ∨ isAP n (x &&& y) = true) :
    ∃ x ∈ F, x &&& c = 0 := by
  classical
  by_contra h
  exact hmiss ((coveredAP_mem_iff_hits hv hm ha hc hcov hp hz hinter).mpr
    (fun x hx he => h ⟨x, hx, he⟩))

theorem pivot_hits_remainder {n j : Nat} {F A P : Finset Nat}
    (hv : Valid n F) (hm : MaximalValid n F) (hj : 0 < j ∧ j < 2^n)
    (hp : F \ A ⊆ P) (hja : j ∉ A)
    (hcompat : ∀ a ∈ A, isAP n (j &&& a) = true) :
    ∃ a ∈ P, a ∈ F \ A ∧ (a = j ∨ isAP n (j &&& a) = false) := by
  by_cases hjF : j ∈ F
  · have h := Finset.mem_sdiff.mpr ⟨hjF, hja⟩
    exact ⟨j, hp h, h, Or.inl rfl⟩
  · obtain ⟨a, ha, hbad⟩ := incompatible_of_not_mem hv hm hj hjF
    have hna : a ∉ A := by
      intro h
      have hc := hcompat a h
      simp [hbad] at hc
    have h := Finset.mem_sdiff.mpr ⟨ha, hna⟩
    exact ⟨a, hp h, h, Or.inr hbad⟩

private theorem center_intersection_nonempty {m a b : Nat}
    (ha : contained (2^m) a = true) (hb : contained (2^m) b = true) :
    a &&& b ≠ 0 := by
  have he : 2^m &&& (a &&& b) = 2^m := by
    rw [← Nat.and_assoc, beq_iff_eq.mp ha, beq_iff_eq.mp hb]
  intro hz
  exact (Nat.two_pow_pos m).ne (by simpa only [hz, Nat.and_zero] using he)

def SafeCoreAP (n : Nat) (F : Finset Nat) (d : Nat) : Prop :=
  (0 < d ∧ d < 2^n) ∧ isAP n d = true ∧
    ∀ a ∈ F, a &&& d = 0 ∨ isAP n (a &&& d) = true

theorem covered_safeCoreAP {n d a : Nat} {F : Finset Nat} (hv : Valid n F) (ha : a ∈ F)
    (hd : isAP n d = true) (hsub : contained d a = true) (hzero : isAP n 0 = false)
    (hinter : ∀ a b, isAP n a = true → isAP n b = true → a &&& b = 0 ∨ isAP n (a &&& b) = true) :
    SafeCoreAP n F d := by
  have hpos : 0 < d := Nat.pos_of_ne_zero (fun hz => by simp [hz, hzero] at hd)
  have hle : d ≤ a := by
    have h : d &&& a ≤ a := Nat.and_le_right
    rwa [beq_iff_eq.mp hsub] at h
  exact ⟨⟨hpos, hle.trans_lt (hv.1 a ha).2⟩, hd,
    fun b hb => compatible_with_covered_core hv hb ha hd hsub hinter⟩

theorem centered_union_safeAP_valid {n m : Nat} {F D : Finset Nat}
    (hv : Valid n F) (hD : ∀ d ∈ D, contained (2^m) d = true ∧ SafeCoreAP n F d)
    (hinter : ∀ a b, isAP n a = true → isAP n b = true →
      a &&& b = 0 ∨ isAP n (a &&& b) = true) :
    Valid n ((F.filter fun x => contained (2^m) x = true) ∪ D) := by
  have hcross {x d : Nat} (hx : x ∈ F) (hxc : contained (2^m) x = true) (hd : d ∈ D) :
      isAP n (x &&& d) = true :=
    ((hD d hd).2.2.2 x hx).resolve_left (center_intersection_nonempty hxc (hD d hd).1)
  constructor
  · intro x hx
    exact (Finset.mem_union.mp hx).elim (fun h => hv.1 x (Finset.mem_filter.mp h).1)
      (fun h => (hD x h).2.1)
  · intro x hx y hy hne
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact hv.2 x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hne
    · exact hcross (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2 hy
    · simpa only [Nat.and_comm] using hcross (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2 hx
    · exact (hinter x y (hD x hx).2.2.1 (hD y hy).2.2.1).resolve_left
        (center_intersection_nonempty (hD x hx).1 (hD y hy).1)

theorem centered_union_coveredAP_valid {n m : Nat} {F D : Finset Nat}
    (hv : Valid n F)
    (hD : ∀ d ∈ D, contained (2^m) d = true ∧ isAP n d = true ∧
      ∃ a ∈ F, contained d a = true)
    (hinter : ∀ a b, isAP n a = true → isAP n b = true →
      a &&& b = 0 ∨ isAP n (a &&& b) = true) :
    Valid n ((F.filter fun x => contained (2^m) x = true) ∪ D) := by
  apply centered_union_safeAP_valid hv _ hinter
  intro d hd
  obtain ⟨hc, hap, a, ha, hsub⟩ := hD d hd
  have hpos : 0 < d := Nat.pos_of_ne_zero
    (fun hz => (Nat.two_pow_pos m).ne (by simpa only [contained, hz, Nat.and_zero, beq_iff_eq] using hc))
  have hle : d ≤ a := by
    have h : d &&& a ≤ a := Nat.and_le_right
    rwa [beq_iff_eq.mp hsub] at h
  exact ⟨hc, ⟨hpos, hle.trans_lt (hv.1 a ha).2⟩, hap,
    fun b hb => compatible_with_covered_core hv hb ha hap hsub hinter⟩

theorem safeCoreAP_requirement {n d : Nat} {F : Finset Nat}
    (hv : Valid n F) (hm : MaximalValid n F) (hd : SafeCoreAP n F d) :
    ∃ a ∈ F, a = d ∨ a &&& d = 0 := by
  by_cases h : d ∈ F
  · exact ⟨d, h, Or.inl rfl⟩
  obtain ⟨a, ha, hbad⟩ := incompatible_of_not_mem hv hm hd.1 h
  exact ⟨a, ha, Or.inr ((hd.2.2 a ha).resolve_right (by simpa only [Nat.and_comm] using
    (fun he : isAP n (d &&& a) = true => Bool.false_ne_true (hbad.symm.trans he))))⟩

theorem remainder_card_le_weighted_quotas (R M : Finset Nat) (qual : Nat → Finset Nat)
    (budget : Nat → Nat) (hquota : ∀ m ∈ M, (R \ qual m).card ≤ budget m) :
    (R.card : Nat) ≤ (R.filter fun a => ∀ m ∈ M, a ∈ qual m).card + ∑ m ∈ M, budget m := by
  classical
  let G := R.filter fun a => ∀ m ∈ M, a ∈ qual m
  have hsub : R ⊆ G ∪ M.biUnion (fun m => R \ qual m) := by
    intro a ha
    by_cases h : ∀ m ∈ M, a ∈ qual m
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, h⟩)
    · push_neg at h
      obtain ⟨m, hm, h⟩ := h
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_sdiff.mpr ⟨ha, h⟩⟩)
  calc
    R.card ≤ (G ∪ M.biUnion (fun m => R \ qual m)).card := Finset.card_le_card hsub
    _ ≤ G.card + (M.biUnion (fun m => R \ qual m)).card := Finset.card_union_le _ _
    _ ≤ G.card + ∑ m ∈ M, (R \ qual m).card := Nat.add_le_add_left Finset.card_biUnion_le _
    _ ≤ G.card + ∑ m ∈ M, budget m := Nat.add_le_add_left (Finset.sum_le_sum hquota) _

theorem first_hit {α : Type*} [DecidableEq α] (R : Finset α) (hits : List α) (h : ∃ a ∈ hits, a ∈ R) :
    ∃ before v after, hits = before ++ v :: after ∧ v ∈ R ∧ ∀ a ∈ before, a ∉ R := by
  induction hits with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hx : x ∈ R
    · exact ⟨[], x, xs, rfl, hx, by simp⟩
    · obtain ⟨b, hb, hbR⟩ := h
      have hbxs : b ∈ xs := (List.mem_cons.mp hb).resolve_left (fun he => hx (he ▸ hbR))
      obtain ⟨before, v, after, he, hv, hbefore⟩ := ih ⟨b, hbxs, hbR⟩
      exact ⟨x :: before, v, after, congrArg (x :: ·) he, hv, fun a ha =>
        (List.mem_cons.mp ha).elim (fun h => h ▸ hx) (hbefore a)⟩

theorem residual_after_first_hit {n : Nat} {F A P : Finset Nat} (hits : List Nat)
    (hv : Valid n F) (hp : F \ A ⊆ P) (hh : ∃ a ∈ hits, a ∈ F \ A) :
    ∃ before v after, hits = before ++ v :: after ∧ v ∈ F \ A ∧
      F \ insert v A ⊆
        ((P \ before.toFinset).erase v).filter (fun a => isAP n (v &&& a) = true) := by
  obtain ⟨before, v, after, he, hvr, hbefore⟩ := first_hit (F \ A) hits hh
  refine ⟨before, v, after, he, hvr, ?_⟩
  intro a ha
  obtain ⟨haF, haI⟩ := Finset.mem_sdiff.mp ha
  have hne : a ≠ v := fun h => haI (h ▸ Finset.mem_insert_self v A)
  have haR : a ∈ F \ A := Finset.mem_sdiff.mpr ⟨haF, fun h => haI (Finset.mem_insert_of_mem h)⟩
  have hab : a ∉ before.toFinset := fun h => hbefore a (List.mem_toFinset.mp h) haR
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_sdiff.mpr ⟨hp haR, hab⟩⟩,
      hv.2 v (Finset.mem_sdiff.mp hvr).1 a haF hne.symm⟩

end Erdos272
