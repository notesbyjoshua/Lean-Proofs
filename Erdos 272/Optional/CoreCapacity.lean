import ErdosReplay.Checker
import Optional.CoreReplayRules

namespace ErdosReplay
open Erdos272

private theorem bound_eq (n m : Nat) :
    bound n m = 1+n*(n-1)/2+(min m (n-1-m))/2 := rfl

/-- The initial and residual quotas use the same centered-family bound.
A covered centered progression in D contributes even if it is absent from F. -/
theorem packed_safe_quota {n m : Nat} {F H D Q : Finset Nat}
    {C : StarBridge.Partition} (hcheck : StarBridge.partitionOK n m C = true)
    (hv : Valid n F) (hh : H ⊆ F)
    (hD : ∀ d ∈ D, contained (2^m) d = true ∧ SafeCoreAP n F d)
    (hQ : ∀ a ∈ F, a ∉ Q → contained (2^m) a = true ∧ a ∉ D)
    (hinter : ∀ a b, isAP n a = true → isAP n b = true →
      a &&& b = 0 ∨ isAP n (a &&& b) = true) :
    (((F \ H) \ Q).card : Int) ≤ (bound n m : Int) - D.card - (H \ Q).card := by
  have hvU := centered_union_safeAP_valid hv hD hinter
  have hcap := centered_capacity_sdiff hvU (fun d hd => (hD d hd).1) hcheck
  have hsub : F \ Q ⊆ (F.filter (fun a => contained (2^m) a = true)) \ D := by
    intro a ha
    obtain ⟨haF, haQ⟩ := Finset.mem_sdiff.mp ha
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨haF, (hQ a haF haQ).1⟩, (hQ a haF haQ).2⟩
  have hc := Finset.card_le_card hsub
  have hHQ : H \ Q ⊆ F \ Q := Finset.sdiff_subset_sdiff hh (Finset.Subset.refl Q)
  have hs := Finset.card_sdiff_add_card_eq_card hHQ
  have he : (F \ Q) \ (H \ Q) = (F \ H) \ Q := by
    ext a
    simp only [Finset.mem_sdiff]
    tauto
  rw [he] at hs
  rw [bound_eq]
  omega

theorem packed_center_quota {n m : Nat} {F H D Q : Finset Nat}
    {C : StarBridge.Partition} (hcheck : StarBridge.partitionOK n m C = true)
    (hv : Valid n F) (hh : H ⊆ F)
    (hD : ∀ d ∈ D, contained (2^m) d = true ∧ isAP n d = true ∧
      ∃ a ∈ F, contained d a = true)
    (hQ : ∀ a ∈ F, a ∉ Q → contained (2^m) a = true ∧ a ∉ D)
    (hinter : ∀ a b, isAP n a = true → isAP n b = true →
      a &&& b = 0 ∨ isAP n (a &&& b) = true) :
    (((F \ H) \ Q).card : Int) ≤ (bound n m : Int) - D.card - (H \ Q).card := by
  apply packed_safe_quota hcheck hv hh _ hQ hinter
  intro d hd
  obtain ⟨hc, hap, a, ha, hsub⟩ := hD d hd
  have hpos : 0 < d := Nat.pos_of_ne_zero
    (fun hz => (Nat.two_pow_pos m).ne (by simpa only [contained, hz, Nat.and_zero, beq_iff_eq] using hc))
  have hle : d ≤ a := by
    have h : d &&& a ≤ a := Nat.and_le_right
    rwa [beq_iff_eq.mp hsub] at h
  exact ⟨hc, ⟨hpos, hle.trans_lt (hv.1 a ha).2⟩, hap,
    fun b hb => compatible_with_covered_core hv hb ha hap hsub hinter⟩

/-- The difference of covered AP counts accounts for the new APs through
the chosen center. Selected non-APs contribute separately. -/
theorem packed_safe_cost {n m : Nat} {F covered newly nonAP added : Finset Nat}
    {C : StarBridge.Partition} (hcheck : StarBridge.partitionOK n m C = true) (hv : Valid n F)
    (hAP : ∀ d ∈ covered ∪ newly, contained (2^m) d = true ∧ SafeCoreAP n F d)
    (hNon : ∀ x ∈ nonAP ∪ added, x ∈ F ∧ contained (2^m) x = true ∧ isAP n x = false)
    (hinter : ∀ a b, isAP n a = true → isAP n b = true →
      a &&& b = 0 ∨ isAP n (a &&& b) = true) :
    (((newly \ covered).card + (added \ nonAP).card : Nat) : Int) ≤
      (bound n m : Int) - covered.card - nonAP.card := by
  let D := covered ∪ newly
  let N := nonAP ∪ added
  have hvU := centered_union_safeAP_valid hv hAP hinter
  have hcap := centered_capacity_sdiff hvU (fun d hd => (hAP d hd).1) hcheck
  have hsub : N ⊆ (F.filter fun a => contained (2^m) a = true) \ D := by
    intro a ha
    obtain ⟨haF, haM, haAP⟩ := hNon a ha
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨haF, haM⟩,
      fun haD => Bool.false_ne_true (haAP.symm.trans (hAP a haD).2.2.1)⟩
  have hc := Finset.card_le_card hsub
  have hd := Finset.card_sdiff_add_card_eq_card (Finset.subset_union_left : covered ⊆ D)
  have hn := Finset.card_sdiff_add_card_eq_card (Finset.subset_union_left : nonAP ⊆ N)
  simp only [D, N, Finset.union_sdiff_left] at hd hn hc
  rw [bound_eq]
  omega

theorem packed_dynamic_cost {n m : Nat} {F covered newly nonAP added : Finset Nat}
    {C : StarBridge.Partition} (hcheck : StarBridge.partitionOK n m C = true) (hv : Valid n F)
    (hAP : ∀ d ∈ covered ∪ newly, contained (2^m) d = true ∧ isAP n d = true ∧
      ∃ a ∈ F, contained d a = true)
    (hNon : ∀ x ∈ nonAP ∪ added, x ∈ F ∧ contained (2^m) x = true ∧ isAP n x = false)
    (hinter : ∀ a b, isAP n a = true → isAP n b = true →
      a &&& b = 0 ∨ isAP n (a &&& b) = true) :
    (((newly \ covered).card + (added \ nonAP).card : Nat) : Int) ≤
      (bound n m : Int) - covered.card - nonAP.card := by
  apply packed_safe_cost hcheck hv _ hNon hinter
  intro d hd
  obtain ⟨hc, hap, a, ha, hsub⟩ := hAP d hd
  have hpos : 0 < d := Nat.pos_of_ne_zero
    (fun hz => (Nat.two_pow_pos m).ne (by simpa only [contained, hz, Nat.and_zero, beq_iff_eq] using hc))
  have hle : d ≤ a := by
    have h : d &&& a ≤ a := Nat.and_le_right
    rwa [beq_iff_eq.mp hsub] at h
  exact ⟨hc, ⟨hpos, hle.trans_lt (hv.1 a ha).2⟩, hap,
    fun b hb => compatible_with_covered_core hv hb ha hap hsub hinter⟩

theorem prune_zero_quota {F H Q : Finset Nat}
    (hq : (((F \ H) \ Q).card : Int) ≤ 0) : F \ H ⊆ Q := by
  intro a ha
  by_contra hnot
  have he : 0 < ((F \ H) \ Q).card := Finset.card_pos.mpr ⟨a, Finset.mem_sdiff.mpr ⟨ha, hnot⟩⟩
  omega

end ErdosReplay
