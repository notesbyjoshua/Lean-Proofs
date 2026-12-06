import N15.PackedRankCapacity
import N15.RankPatterns

namespace Erdos272.N15

private def payloads : Array String :=
  #[include_str "rank-capacity/00.txt", include_str "rank-capacity/01.txt",
    include_str "rank-capacity/02.txt", include_str "rank-capacity/03.txt",
    include_str "rank-capacity/04.txt", include_str "rank-capacity/05.txt",
    include_str "rank-capacity/06.txt", include_str "rank-capacity/07.txt",
    include_str "rank-capacity/08.txt"]

private def capCase (i : Fin 9) : Bool :=
  checkPackedRankCapacity (rankCatalogue[i.val]?.getD []) (payloads[i.val]?.getD "")

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem capacityCases_checked : ∀ i : Fin 9, capCase i = true := by native_decide

theorem rankCatalogue_card {F : Finset Nat} {A : List Nat} (ha : A ∈ rankCatalogue)
    (hv : Valid 15 F) (hstar : ¬ Starred 15 F) (hA : A.toFinset ⊆ F) :
    F.card < 110 := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
  let j : Fin 9 := ⟨i.val, i.isLt⟩
  have hc := capacityCases_checked j
  have he : rankCatalogue[j.val]?.getD [] = rankCatalogue.get i := by
    simp [j, List.get_eq_getElem]
  unfold capCase at hc
  rw [he] at hc
  exact checkPackedRankCapacity_sound hc hv hstar hA

end Erdos272.N15

#print axioms Erdos272.N15.rankCatalogue_card
