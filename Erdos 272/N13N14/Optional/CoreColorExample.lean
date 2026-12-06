import Optional.CoreCoverage
import Optional.CoreContextQuotas
import ErdosReplay.Cases.Case0000
import ErdosReplay.Cases.Case0208

namespace ErdosReplay.CoreColorExample
open Erdos272

private opaque c : Context :=
  (makeCore 0 Case0208.spec Case0208.pool).toOption.getD default

private def selected : List Nat := listedCores Case0208.spec
private def excluded : List Nat := [508,1016,2032,16256]

private def root : State := ⟨full c.p.size, 0, 0⟩

private def nextChoice (s : State) (pos : Nat) : Nat :=
  match coreStep c Case0208.tree.toUTF8 s pos with
  | .ok (.branch _ [i]) => i
  | _ => 0

private def v1 : Nat := nextChoice root 0
private def first : State := coreChild c root v1
private def v2 : Nat := nextChoice first 1
private def final : State := coreChild c first v2

private theorem first_lt : v1 < c.p.size := by native_decide
private theorem second_lt : v2 < c.p.size := by native_decide
private def i1 : Fin c.p.size := ⟨v1, first_lt⟩
private def i2 : Fin c.p.size := ⟨v2, second_lt⟩

private def requirementAt (pos : Nat) : Bits :=
  match readNode Case0208.tree.toUTF8 pos with
  | .ok (t, j) => if t = tag 'r' ∧ 0 ≤ j then c.req[j.toNat]! else 0
  | .error _ => 0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem size : c.n = 14 := by native_decide
private theorem hgraph : checkCoreAdjacency c = true := by native_decide

private theorem hp : checkCorePool 14 selected excluded [] [] c.p = true := by native_decide

private theorem selected_ap : ∀ a ∈ selected.toFinset, isAP 14 a = true := by native_decide
private theorem excluded_seven :
    ∀ a ∈ excluded.toFinset, a ∈ (apMasks 14 7).toFinset ∧ a ∉ selected.toFinset := by
  native_decide

private theorem req1 : decodeMask c.p.size (requirementAt 0) = {i1} := by native_decide
private theorem req2 : decodeMask c.p.size (first.v &&& requirementAt 1) = {i2} := by native_decide

private theorem enc :
    ∀ i : Fin c.p.size,
      (contained 10922 c.p[i] = true → i ∈ decodeMask c.p.size (requirementAt 0)) ∧
      (contained 5461 c.p[i] = true → i ∈ decodeMask c.p.size (requirementAt 1)) := by native_decide

private theorem unique : Function.Injective (fun i : Fin c.p.size => c.p[i]) := by
  have h : c.p.toList.Nodup := by native_decide
  intro i j he
  exact Fin.ext (h.getElem_inj_iff.mp (by simpa using he))

private theorem req2_fresh : first.h &&& requirementAt 1 = 0 := by native_decide

private def colors : Array Bits := greedy c.adj final.v
private theorem final_coloring : checkColors c.adj final.v colors = true := by native_decide
private theorem final_bound : colors.size < target c.n - count final.h := by native_decide

theorem case0208_bound (F : Finset Nat) (hv : Valid 14 F) (hn : ¬ Starred 14 F)
    (hfit : FitsCore Case0208.spec F) : F.card ≤ 95 := by
  have hc : covered7 14 F = selected.toFinset :=
    Finset.Subset.antisymm (hfit.2.1 rfl) hfit.1
  have hcovered (a : Nat) (h : a ∈ selected.toFinset) :
      isAP 14 a = true ∧ ∃ b ∈ F, contained a b = true :=
    ⟨selected_ap a h, (Finset.mem_filter.mp (hc.symm ▸ h : a ∈ covered7 14 F)).2⟩
  have huncovered (a : Nat) (ha : a ∈ excluded.toFinset) (b : Nat) (hb : b ∈ F) :
      contained a b = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have ht := excluded_seven a ha
    have hmem : a ∈ covered7 14 F := Finset.mem_filter.mpr ⟨ht.1, b, hb, h⟩
    exact ht.2 (hc ▸ hmem)
  have hpool := family_subset_coreCandidatePool (present := ∅) (absent := ∅) hv
    (minTwo_of_nonstar F hv hn smallIsSingleton14 singletonForces14)
    hcovered huncovered (Finset.empty_subset _) (Finset.disjoint_empty_right _) apIntersection14
  have hroot : F ⊆ stateMasks c.p root.v := by
    change F ⊆ stateMasks c.p (full c.p.size)
    rw [stateMasks_full_eq_pool]
    exact hpool.trans (by simpa only [List.toFinset_nil] using checkCorePool_sound hp)
  have htrack : CoreTracks c F root := by
    refine ⟨?_, Finset.sdiff_subset.trans hroot, ?_⟩
    · change stateMasks c.p 0 ⊆ F
      simp [stateMasks_zero]
    · intro i hi a ha
      have h : a ∈ stateMasks c.p 0 := ha
      simp [stateMasks_zero] at h
  have hit (a r : Nat) (ha : a ∈ selected.toFinset)
      (he : ∀ i : Fin c.p.size, contained a c.p[i] = true → i ∈ decodeMask c.p.size r) :
      ∃ i ∈ decodeMask c.p.size r, c.p[i] ∈ F := by
    obtain ⟨b, hb, h⟩ := (hcovered a ha).2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hroot hb)
    exact ⟨i, he i h, hb⟩
  have hg := checkCoreAdjacency_sound hgraph
  have hv' : Valid c.n F := size.symm ▸ hv
  have hi1 := packed_requirement_select i1 req1 (hit 10922 (requirementAt 0)
    (by native_decide) (fun i => (enc i).1))
  have hfirst : CoreTracks c F first := htrack.select hg hv' i1 hi1
  obtain ⟨j, hj, hjF⟩ := packed_requirement_hits unique hfirst.remainder
    (hit 5461 (requirementAt 1) (by native_decide) (fun i => (enc i).2)) req2_fresh
  have he : j = i2 := Finset.mem_singleton.mp (req2 ▸ hj)
  subst j
  have hfinal : CoreTracks c F final := hfirst.select hg hv' i2 (Finset.mem_sdiff.mp hjF).1
  by_contra hbad
  have hlarge : target c.n ≤ F.card := by rw [size]; change 96 ≤ F.card; omega
  exact coreColor_closed hg hv' hlarge hfinal final_coloring final_bound

theorem case0208_replay_bound (F : Finset Nat) (hv : Valid 14 F) (hm : MaximalValid 14 F)
    (hn : ¬ Starred 14 F) (hfit : FitsCore Case0208.spec F) : F.card ≤ 95 :=
  Nat.le_sub_one_of_lt (acceptsCore_sound Case0208.accepted hv hm hn hfit)

theorem case0000_replay_bound (F : Finset Nat) (hv : Valid 14 F) (hm : MaximalValid 14 F)
    (hn : ¬ Starred 14 F) (hfit : FitsCore Case0000.spec F) : F.card ≤ 95 :=
  Nat.le_sub_one_of_lt (acceptsCore_sound Case0000.accepted hv hm hn hfit)

end ErdosReplay.CoreColorExample

#print axioms ErdosReplay.CoreColorExample.case0208_bound

#print axioms ErdosReplay.acceptsCore_sound
#print axioms ErdosReplay.CoreColorExample.case0208_replay_bound
