import Optional.Family
import Optional.Partitions

namespace ErdosReplay.StarBridge
open Erdos272

theorem centered_of_partition {n m : Nat} {C : Partition} (h : partitionOK n m C = true)
    (F : Finset Nat) (hv : Valid n F)
    (hm : ∀ a ∈ F, contained (2^m) a = true) :
    F.card ≤ 1+n*(n-1)/2+(min m (n-1-m))/2 := by
  simp only [partitionOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true] at h
  obtain ⟨⟨hlen, hcover⟩, hind⟩ := h
  refine (independentCover_bound F hv C ?_ ?_).trans hlen
  · intro a ha
    have hr := (hv.1 a ha).2
    have hsorted : a ∈ C.flatten.mergeSort := by
      rw [hcover]
      exact List.mem_filter.mpr ⟨List.mem_range.mpr hr, hm a ha⟩
    obtain ⟨cls, hcls, haCls⟩ := List.mem_flatten.mp (List.mem_mergeSort.mp hsorted)
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hcls
    exact ⟨i, List.mem_toFinset.mpr haCls⟩
  · intro i a ha b hb hne
    have ha' := List.mem_toFinset.mp ha
    have hb' := List.mem_toFinset.mp hb
    have haFlat : a ∈ C.flatten := List.mem_flatten.mpr ⟨_, List.get_mem C i, ha'⟩
    have haSorted : a ∈ C.flatten.mergeSort := List.mem_mergeSort.mpr haFlat
    rw [hcover] at haSorted
    have haLt := List.mem_range.mp (List.mem_filter.mp haSorted).1
    have he := hind (C.get i) (List.get_mem C i) a ha' b hb'
    simpa [hne, lookup_eq (lt_of_le_of_lt Nat.and_le_left haLt)] using he

private theorem capacity13 : ∀ i : Fin 13, 1+13*(13-1)/2+(min i.val (13-1-i.val))/2 ≤ 82 := by
  decide

private theorem capacity14 : ∀ i : Fin 14, 1+14*(14-1)/2+(min i.val (14-1-i.val))/2 ≤ 95 := by
  decide

theorem star13_bound (F : Finset Nat) (hv : Valid 13 F) (hs : Starred 13 F) :
    F.card ≤ 82 := by
  obtain ⟨m, hm⟩ := hs
  exact (centered_of_partition (partitions13_ok m) F hv hm).trans (capacity13 m)

theorem star14_bound (F : Finset Nat) (hv : Valid 14 F) (hs : Starred 14 F) :
    F.card ≤ 95 := by
  obtain ⟨m, hm⟩ := hs
  exact (centered_of_partition (partitions14_ok m) F hv hm).trans (capacity14 m)

end ErdosReplay.StarBridge

#print axioms ErdosReplay.StarBridge.star13_bound
#print axioms ErdosReplay.StarBridge.star14_bound
