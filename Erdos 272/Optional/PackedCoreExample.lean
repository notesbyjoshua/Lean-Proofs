import Optional.PackedCoreState
import Optional.CoreCoverage
import ErdosReplay.Cases.Case0000

namespace ErdosReplay.CoreExample
open Erdos272

private opaque context : Context :=
  (makeCore 0 Case0000.spec Case0000.pool).toOption.getD default

private def selectedList : List Nat := [127,254,508,1016,4064,5461,8128,10922,16256]

private def excludedList : List Nat := [2032]

private def selected : Finset Nat := selectedList.toFinset

private def excluded : Finset Nat := excludedList.toFinset

private def start : State := ⟨full context.p.size, 0, 0⟩

private theorem chosen_lt : 1 < context.p.size := by native_decide

private def chosen : Fin context.p.size := ⟨1, chosen_lt⟩

private def child : State :=
  ⟨start.v &&& context.adj[chosen.val]!, 0, add start.h chosen.val⟩

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def requirementAt (pos : Nat) (expected : Char) : Bits :=
  match readNode Case0000.tree.toUTF8 pos with
  | .ok (t, j) => if t = tag expected ∧ 0 ≤ j then context.req[j.toNat]! else 0
  | .error _ => 0

private def rootReq : Bits := requirementAt 0 'r'

private def leafReq : Bits := requirementAt 1 'R'

private theorem pool_checked :
    checkCorePool 14 selectedList excludedList [] [] context.p = true := by native_decide

private theorem initial_pool :
    coreCandidatePool 14 selected excluded ∅ ∅ ⊆ context.p.toList.toFinset := by
  simpa only [List.toFinset_nil] using checkCorePool_sound pool_checked

private theorem pool_unique :
    Function.Injective (fun i : Fin context.p.size => context.p[i]) := by
  have h : context.p.toList.Nodup := by native_decide
  intro i j he
  apply Fin.ext
  exact h.getElem_inj_iff.mp (by simpa using he)

private theorem root_choice : decodeMask context.p.size rootReq = {chosen} := by
  native_decide

private theorem coverage_encoding :
    ∀ i : Fin context.p.size,
      (contained 5461 context.p[i] = true → i ∈ decodeMask context.p.size rootReq) ∧
      (contained 10922 context.p[i] = true → i ∈ decodeMask context.p.size leafReq) := by
  native_decide

private theorem graph_encoding :
    ∀ i : Fin context.p.size, context.p[i] ≠ context.p[chosen] →
      apFromTable 14 (apLookup 14) (context.p[chosen] &&& context.p[i]) = true →
        context.adj[chosen.val]!.testBit i.val = true := by
  native_decide

private theorem closed : leafReq &&& (child.h ||| child.v) = 0 := by native_decide

private theorem selected_aps : ∀ c ∈ selected, isAP 14 c = true := by native_decide

private theorem excluded_seven : ∀ c ∈ excluded, c ∈ (apMasks 14 7).toFinset := by native_decide

/-- The requirement branch and leaf in the archived first core tree contradict
coverage of exactly its nine selected seven-term progressions. -/
theorem case0000_impossible {F : Finset Nat} (hv : Valid 14 F) (hs : ¬ Starred 14 F)
    (hc : covered7 14 F = selected) : False := by
  have hcovered (c : Nat) (h : c ∈ selected) :
      isAP 14 c = true ∧ ∃ b ∈ F, contained c b = true :=
    ⟨selected_aps c h, (Finset.mem_filter.mp (hc.symm ▸ h :
      c ∈ covered7 14 F)).2⟩
  have huncovered (c : Nat) (h : c ∈ excluded) (x : Nat) (hx : x ∈ F) :
      contained c x = false := by
    apply Bool.eq_false_iff.mpr
    intro ha
    have hm : c ∈ covered7 14 F := Finset.mem_filter.mpr ⟨excluded_seven c h, x, hx, ha⟩
    rw [hc] at hm
    exact Finset.disjoint_left.mp (show Disjoint excluded selected by native_decide) h hm
  have hpool : F ⊆ stateMasks context.p start.v := by
    change F ⊆ stateMasks context.p (full context.p.size)
    rw [stateMasks_full_eq_pool]
    exact (family_subset_coreCandidatePool (present := ∅) (absent := ∅) hv
      (minTwo_of_nonstar F hv hs smallIsSingleton14 singletonForces14)
      hcovered huncovered (Finset.empty_subset _) (Finset.disjoint_empty_right _)
      apIntersection14).trans initial_pool
  have hit (core r : Nat) (hcore : core ∈ selected)
      (he : ∀ i : Fin context.p.size, contained core context.p[i] = true →
        i ∈ decodeMask context.p.size r) :
      ∃ i ∈ decodeMask context.p.size r, context.p[i] ∈ F := by
    obtain ⟨b, hb, hcb⟩ := (hcovered core hcore).2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hpool hb)
    exact ⟨i, he i hcb, hb⟩
  have hroot := hit 5461 rootReq (by native_decide) (fun i => (coverage_encoding i).1)
  have hk := packed_requirement_select chosen root_choice hroot
  have hrem : F \ stateMasks context.p start.h ⊆ stateMasks context.p start.v :=
    (Finset.sdiff_subset : F \ stateMasks context.p start.h ⊆ F).trans hpool
  have hsub : F \ stateMasks context.p child.h ⊆ stateMasks context.p child.v :=
    packed_branch_preserves chosen hv hk hrem (by simpa only [apFromTable_eq] using graph_encoding)
  have hchild : F ⊆ stateMasks context.p child.h ∪ stateMasks context.p child.v := by
    intro a ha
    by_cases h : a ∈ stateMasks context.p child.h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (hsub (Finset.mem_sdiff.mpr ⟨ha, h⟩))
  have hleaf := hit 10922 leafReq (by native_decide) (fun i => (coverage_encoding i).2)
  exact packed_requirement_leaf pool_unique hchild hleaf closed

private theorem listed_case0000 : (listedCores Case0000.spec).toFinset = selected := by
  native_decide

theorem case0000_bound (F : Finset Nat) (hv : Valid 14 F) (hs : ¬ Starred 14 F)
    (hfit : FitsCore Case0000.spec F) : F.card ≤ 95 := by
  obtain ⟨hsub, hexact, _⟩ := hfit
  have he := Finset.Subset.antisymm (hexact rfl) hsub
  exact (case0000_impossible hv hs (he.trans listed_case0000)).elim

end ErdosReplay.CoreExample

#print axioms ErdosReplay.CoreExample.case0000_impossible
#print axioms ErdosReplay.CoreExample.case0000_bound
