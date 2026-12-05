import Optional.CoreReflection
import Mathlib.Data.List.Sublists

namespace ErdosReplay
open Erdos272

def listedCores (s : CoreSpec) : List Nat :=
  (coreSelected s).toList

def FitsCore (s : CoreSpec) (F : Finset Nat) : Prop :=
  (listedCores s).toFinset ⊆ covered7 s.n F ∧
  (s.isExact = true → covered7 s.n F ⊆ (listedCores s).toFinset) ∧
  (0 ≤ s.memberPat → ∀ i : Fin (listedCores s).length,
    s.memberPat.toNat.testBit i.val = true ↔ (listedCores s)[i] ∈ F)

private def headerMatches (n : Nat) (C M : List Nat) (s : CoreSpec) (ds : List Nat) : Bool :=
  (s.n == n) && ds.all C.contains && (!s.isExact || C.all ds.contains) &&
    (decide (s.memberPat < 0) ||
      (List.finRange ds.length).all (fun i => s.memberPat.toNat.testBit i.val == M.contains ds[i]))

/-- Verify coverage using a representative of every covered-core set and every
possible membership choice among those cores. Header order is irrelevant. -/
def checkCoreCover (n : Nat) (headers : List CoreSpec) : Bool :=
  let prepared := (headers.filter fun s => s.n == n).map fun s => (s, listedCores s)
  ((coreList n).toList.sublists).all fun C =>
    decide (C.length < 4) ||
      (let Cr := C.map (reflected n)
       (prepared.any fun (s, ds) => decide (s.memberPat < 0) &&
          (headerMatches n C [] s ds || headerMatches n Cr [] s ds)) ||
       (C.sublists.all fun M =>
         let Mr := M.map (reflected n)
         prepared.any fun (s, ds) => headerMatches n C M s ds || headerMatches n Cr Mr s ds))

theorem coreList_eq {n : Nat} (hn : n = 13 ∨ n = 14) :
    (coreList n).toList.toFinset = (apMasks n 7).toFinset := by
  rcases hn with rfl | rfl <;> native_decide

private theorem matched_fits {n : Nat} {F : Finset Nat} {C M : List Nat} {s : CoreSpec}
    (hC : C.toFinset = covered7 n F) (hM : M.toFinset = C.toFinset ∩ F)
    (hm : headerMatches n C M s (listedCores s) = true) : s.n = n ∧ FitsCore s F := by
  simp only [headerMatches, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.all_eq_true, List.contains_iff_mem, Bool.not_eq_true', decide_eq_true_eq,
    List.mem_finRange, true_implies] at hm
  obtain ⟨⟨⟨hs, hsub⟩, hex⟩, hpat⟩ := hm
  refine ⟨hs, ?_⟩
  unfold FitsCore
  rw [hs, ← hC]
  refine ⟨fun x hx => List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx)), ?_, ?_⟩
  · intro ht x hx
    exact List.mem_toFinset.mpr ((hex.resolve_left (by simp [ht])) x (List.mem_toFinset.mp hx))
  · intro hp i
    have hi := hpat.resolve_left (not_lt_of_ge hp) i
    rw [hi, List.contains_iff_mem, ← List.mem_toFinset, hM, Finset.mem_inter]
    exact ⟨And.right, fun hf => ⟨List.mem_toFinset.mpr (hsub _ (List.getElem_mem ..)), hf⟩⟩

set_option maxHeartbeats 0 in
theorem checkCoreCover_sound {n B : Nat} (hn : n = 13 ∨ n = 14) {headers : List CoreSpec}
    (hcheck : checkCoreCover n headers = true)
    (hcases : ∀ s ∈ headers, s.n = n → ∀ F : Finset Nat, Valid n F → MaximalValid n F →
      ¬ Starred n F → FitsCore s F → F.card ≤ B)
    {F : Finset Nat} (hv : Valid n F) (hm : MaximalValid n F) (hs : ¬ Starred n F)
    (hf : Four n F) : F.card ≤ B := by
  let U := (coreList n).toList
  let C := U.filter (fun c => c ∈ covered7 n F)
  let M := C.filter (fun c => c ∈ F)
  have hc : C.toFinset = covered7 n F := by
    ext a
    have ha : a ∈ U ↔ a ∈ (apMasks n 7).toFinset := by
      rw [← List.mem_toFinset, show U.toFinset = (apMasks n 7).toFinset from coreList_eq hn]
    constructor
    · intro h
      exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp h)).2
    · intro h
      apply List.mem_toFinset.mpr
      exact List.mem_filter.mpr ⟨ha.mpr (Finset.mem_filter.mp h).1, decide_eq_true h⟩
  have hM : M.toFinset = C.toFinset ∩ F := by
    ext a
    simp [M]
  have hC : C ∈ U.sublists := List.mem_sublists.mpr List.filter_sublist
  have hMes : M ∈ C.sublists := List.mem_sublists.mpr List.filter_sublist
  have hlen := (show 4 ≤ (covered7 n F).card from hf).trans
    (hc ▸ List.toFinset_card_le C)
  unfold checkCoreCover at hcheck
  have h := List.all_eq_true.mp hcheck C hC
  rw [Bool.or_eq_true, decide_eq_true_eq] at h
  have hlarge := h.resolve_left (not_lt_of_ge hlen)
  rw [Bool.or_eq_true] at hlarge
  have hmatches : ((headers.filter (fun s => s.n == n)).map (fun s => (s, listedCores s))).any
      (fun (s, ds) => headerMatches n C M s ds ||
        headerMatches n (C.map (reflected n)) (M.map (reflected n)) s ds) = true := by
    rcases hlarge with hall | hsplit
    · obtain ⟨⟨s, ds⟩, hmem, hmatch⟩ := List.any_eq_true.mp hall
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
      refine List.any_eq_true.mpr ⟨(s, ds), hmem, ?_⟩
      simpa only [headerMatches, hmatch.1, decide_true, Bool.true_or] using hmatch.2
    · exact List.all_eq_true.mp hsplit M hMes
  obtain ⟨pair, hmem, hfit⟩ := List.any_eq_true.mp hmatches
  obtain ⟨s, hsm, rfl⟩ := List.mem_map.mp hmem
  have hsHead := (List.mem_filter.mp hsm).1
  rw [Bool.or_eq_true] at hfit
  rcases hfit with hd | hr
  · obtain ⟨hsn, ht⟩ := matched_fits hc hM hd
    exact hcases s hsHead hsn F hv hm hs ht
  · let R := F.image (reflected n)
    have image_eq (L : List Nat) :
        (L.map (reflected n)).toFinset = L.toFinset.image (reflected n) := by
      ext a
      simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
    have hc' : (C.map (reflected n)).toFinset = covered7 n R := by
      rw [image_eq, hc, covered7_reflected hn hv]
    have hm' : (M.map (reflected n)).toFinset = (C.map (reflected n)).toFinset ∩ R := by
      simp only [image_eq, hM]
      ext a
      constructor
      · rintro ha
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨hbC, hbF⟩ := Finset.mem_inter.mp hb
        exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hbC, Finset.mem_image_of_mem _ hbF⟩
      · intro ha
        obtain ⟨haC, haF⟩ := Finset.mem_inter.mp ha
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp haC
        obtain ⟨d, hd, he⟩ := Finset.mem_image.mp haF
        have hb' : b < 2^n := by
          rw [hc] at hb
          obtain ⟨_, x, hx, hbx⟩ := Finset.mem_filter.mp hb
          have hh : b &&& x ≤ x := Nat.and_le_right
          rw [beq_iff_eq.mp hbx] at hh
          exact hh.trans_lt (hv.1 x hx).2
        have hbd : b = d := (reflected_involutive hn hb').symm.trans
          ((congrArg (reflected n) he.symm).trans (reflected_involutive hn (hv.1 d hd).2))
        exact Finset.mem_image_of_mem _ (Finset.mem_inter.mpr ⟨hb, hbd ▸ hd⟩)
    obtain ⟨hsn, ht⟩ := matched_fits hc' hm' hr
    have hbound := hcases s hsHead hsn R (valid_reflected hn hv) (reflected_maximal hn hv hm)
      (reflected_nonstarred hn hv hs) ht
    exact (reflected_card hn hv) ▸ hbound

end ErdosReplay
