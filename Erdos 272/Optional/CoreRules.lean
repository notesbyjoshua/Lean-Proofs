import Optional.StarBridge
import Optional.AnchorRules
import Mathlib.Data.Nat.Find

namespace Erdos272

def MaximalValid (n : Nat) (F : Finset Nat) : Prop :=
  ∀ G : Finset Nat, Valid n G → F ⊆ G → G = F

/-- Every valid family extends to a maximal one in the finite universe. -/
theorem maximalExtension (n : Nat) (F : Finset Nat) (hv : Valid n F) :
    ∃ G : Finset Nat, F ⊆ G ∧ Valid n G ∧ MaximalValid n G := by
  classical
  have bound (G : Finset Nat) (hg : Valid n G) : G.card ≤ 2^n := by
    have hsub : G ⊆ Finset.range (2^n) := fun a ha => Finset.mem_range.mpr (hg.1 a ha).2
    simpa using Finset.card_le_card hsub
  let P : Nat → Prop := fun k => ∃ G : Finset Nat,
    F ⊆ G ∧ Valid n G ∧ 2^n - G.card = k
  have hP : ∃ k, P k := ⟨2^n - F.card, F, fun _ h => h, hv, rfl⟩
  obtain ⟨G, hFG, hG, hd⟩ := Nat.find_spec hP
  refine ⟨G, hFG, hG, ?_⟩
  intro H hH hGH
  have hm : P (2^n - H.card) :=
    ⟨H, fun a ha => hGH (hFG ha), hH, rfl⟩
  have hmin := Nat.find_min' hP hm
  have hbG := bound G hG
  have hbH := bound H hH
  have hc : H.card ≤ G.card := by omega
  exact (Finset.eq_of_subset_of_card_le hGH hc).symm

theorem valid_insert_of_compatible {n d : Nat} {F : Finset Nat} (hv : Valid n F)
    (hd : 0 < d ∧ d < 2^n)
    (hcompat : ∀ a ∈ F, d ≠ a → isAP n (d &&& a) = true) :
    Valid n (insert d F) := by
  constructor
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hd
    · exact hv.1 a ha
  · intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with hae | ha
    · rw [hae] at hab ⊢
      exact hcompat b ((Finset.mem_insert.mp hb).resolve_left hab.symm) hab
    · rcases Finset.mem_insert.mp hb with hbe | hb
      · rw [hbe, Nat.and_comm]
        exact hcompat a ha (fun h => hab (h.symm.trans hbe.symm))
      · exact hv.2 a ha b hb hab

theorem incompatible_of_not_mem {n d : Nat} {F : Finset Nat} (hv : Valid n F)
    (hm : MaximalValid n F) (hd : 0 < d ∧ d < 2^n) (hdf : d ∉ F) :
    ∃ a ∈ F, isAP n (d &&& a) = false := by
  classical
  by_contra h
  have hinsert := valid_insert_of_compatible hv hd (d := d) (by
    intro a ha _
    cases he : isAP n (d &&& a)
    · exact False.elim (h ⟨a, ha, he⟩)
    · rfl)
  have he := hm _ hinsert (Finset.subset_insert _ _)
  exact hdf (he ▸ Finset.mem_insert_self d F)

theorem centered_capacity_sdiff {n m : Nat} {F D : Finset Nat}
    (hv : Valid n ((F.filter fun a => contained (2^m) a = true) ∪ D))
    (hm : ∀ a ∈ D, contained (2^m) a = true)
    {C : ErdosReplay.StarBridge.Partition} (hc : ErdosReplay.StarBridge.partitionOK n m C = true) :
    ((F.filter fun a => contained (2^m) a = true) \ D).card + D.card ≤
      1+n*(n-1)/2+(min m (n-1-m))/2 := by
  let G := F.filter fun a => contained (2^m) a = true
  have hcenter : ∀ a ∈ G ∪ D, contained (2^m) a = true := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact (Finset.mem_filter.mp ha).2
    · exact hm a ha
  have h := ErdosReplay.StarBridge.centered_of_partition hc _ hv hcenter
  have hsub : D ⊆ G ∪ D := Finset.subset_union_right
  have he := Finset.card_sdiff_add_card_eq_card hsub
  rw [Finset.union_sdiff_right] at he
  exact he.trans_le h

theorem compatible_with_covered_core {n a b c : Nat} {F : Finset Nat}
    (hv : Valid n F) (ha : a ∈ F) (hb : b ∈ F)
    (hc : isAP n c = true) (hsub : contained c b = true)
    (hinter : ∀ x y, isAP n x = true → isAP n y = true →
      x &&& y = 0 ∨ isAP n (x &&& y) = true) :
    a &&& c = 0 ∨ isAP n (a &&& c) = true := by
  have hcb : c &&& b = c := beq_iff_eq.mp hsub
  by_cases he : a = b
  · subst b
    right
    rwa [Nat.and_comm, hcb]
  · have hap := hv.2 a ha b hb he
    have hi := hinter (a &&& b) c hap hc
    rwa [Nat.and_assoc, Nat.and_comm b c, hcb] at hi

theorem coveredAP_mem_iff_hits {n a c : Nat} {F : Finset Nat}
    (hv : Valid n F) (hm : MaximalValid n F) (ha : a ∈ F) (hc : isAP n c = true)
    (hsub : contained c a = true) (hpos : 0 < c) (hzero : isAP n 0 = false)
    (hinter : ∀ x y, isAP n x = true → isAP n y = true →
      x &&& y = 0 ∨ isAP n (x &&& y) = true) :
    c ∈ F ↔ ∀ x ∈ F, x &&& c ≠ 0 := by
  have hca : c &&& a = c := beq_iff_eq.mp hsub
  constructor
  · intro hmem x hx hz
    by_cases hxc : x = c
    · subst x
      simp [Nat.ne_of_gt hpos] at hz
    · have h := hv.2 x hx c hmem hxc
      simp [hz, hzero] at h
  · intro hhit
    by_contra hmiss
    have hlt : c < 2^n := by
      have hb : c &&& a ≤ a := Nat.and_le_right
      rw [hca] at hb
      exact lt_of_le_of_lt hb (hv.1 a ha).2
    obtain ⟨x, hx, hxC⟩ := incompatible_of_not_mem hv hm ⟨hpos, hlt⟩ hmiss
    have hp := (compatible_with_covered_core hv hx ha hc hsub hinter).resolve_left (hhit x hx)
    rw [Nat.and_comm] at hp
    simp [hp] at hxC

noncomputable def covered7 (n : Nat) (F : Finset Nat) : Finset Nat := by
  classical
  exact (apMasks n 7).toFinset.filter (fun p => ∃ a ∈ F, contained p a = true)

def Four (n : Nat) (F : Finset Nat) : Prop := 4 ≤ (covered7 n F).card

private theorem four_of_eleven {n : Nat} {F : Finset Nat} {a p : Nat}
    (h : ∀ t ∈ (apMasks n 11).toFinset,
      4 ≤ ((apMasks n 7).toFinset.filter fun c => contained c t = true).card)
    (ha : a ∈ F) (hp : p ∈ (apMasks n 11).toFinset) (hpa : contained p a = true) :
    Four n F := by
  have hsub : (apMasks n 7).toFinset.filter (fun c => contained c p = true) ⊆ covered7 n F := by
    intro c hc
    obtain ⟨hc7, hcP⟩ := Finset.mem_filter.mp hc
    have hcp : c &&& p = c := beq_iff_eq.mp hcP
    have hpa : p &&& a = p := beq_iff_eq.mp hpa
    apply Finset.mem_filter.mpr
    refine ⟨hc7, a, ha, beq_iff_eq.mpr ?_⟩
    rw [← hcp, Nat.and_assoc, hpa]
  exact (h p hp).trans (Finset.card_le_card hsub)

theorem four_of_eleven13 {F : Finset Nat} {a p : Nat} (ha : a ∈ F)
    (hp : p ∈ (apMasks 13 11).toFinset) (hpa : contained p a = true) : Four 13 F :=
  four_of_eleven (by native_decide) ha hp hpa

theorem four_of_eleven14 {F : Finset Nat} {a p : Nat} (ha : a ∈ F)
    (hp : p ∈ (apMasks 14 11).toFinset) (hpa : contained p a = true) : Four 14 F :=
  four_of_eleven (by native_decide) ha hp hpa

private def checkAPIntersection (n : Nat) : Bool :=
  let aps := allAPs n
  let table := apLookup n
  let rel := apFromTable n table
  aps.all fun a => aps.all fun b => a &&& b == 0 || rel (a &&& b)

private theorem apIntersection_of_check {n : Nat} (h : checkAPIntersection n = true)
    (a b : Nat) (ha : isAP n a = true) (hb : isAP n b = true) :
    a &&& b = 0 ∨ isAP n (a &&& b) = true := by
  simp only [checkAPIntersection, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, apFromTable_eq] at h
  exact h a (List.contains_iff_mem.mp ha) b (List.contains_iff_mem.mp hb)

theorem apIntersection13 (a b : Nat) (ha : isAP 13 a = true) (hb : isAP 13 b = true) :
    a &&& b = 0 ∨ isAP 13 (a &&& b) = true :=
  apIntersection_of_check (by native_decide) a b ha hb

theorem apIntersection14 (a b : Nat) (ha : isAP 14 a = true) (hb : isAP 14 b = true) :
    a &&& b = 0 ∨ isAP 14 (a &&& b) = true :=
  apIntersection_of_check (by native_decide) a b ha hb

end Erdos272
