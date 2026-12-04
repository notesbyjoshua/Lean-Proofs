import Erdos272N13N14_corrected
import ErdosReplay.StarData

/-! Optional adapter to the existing combined Lean draft. It uses the old
    independentCover_bound theorem; no external C++ result is assumed.
    This file requires that the original draft has been compiled as a module.
    This adapter, like the rest of the new project, has not been compiled here. -/
namespace ErdosReplay.StarBridge
open Erdos272

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Use the pre-existing, formal independent-cover bound on a centered family. -/
theorem centered_of_cover (n m B : Nat) (C : List (List Nat))
    (hcover : ∀ a ∈ Finset.range (2^n), contained (2^m) a = true →
      ∃ j : Fin C.length, a ∈ (C.get j).toFinset)
    (hind : ∀ j : Fin C.length, ∀ a ∈ (C.get j).toFinset,
      ∀ b ∈ (C.get j).toFinset, a ≠ b → fastAP n (a &&& b) = false)
    (hlen : C.length ≤ B)
    (F : Finset Nat) (hv : Valid n F)
    (hm : ∀ a ∈ F, contained (2^m) a = true) : F.card ≤ B := by
  refine le_trans (independentCover_bound F hv C ?_ ?_) hlen
  · intro a ha
    exact hcover a (Finset.mem_range.mpr (hv.1 a ha).2) (hm a ha)
  · intro j a ha b hb hne
    simpa only [fastAP_eq] using hind j a ha b hb hne

theorem apAgreement13 : ∀ a ∈ Finset.range (2^13), ErdosReplay.ap a = isAP 13 a := by
  native_decide

theorem sizeAgreement13 : ∀ a ∈ Finset.range (2^13), ErdosReplay.count a = setSize 13 a := by
  native_decide

def center13_0 : List (List Nat) := (ErdosReplay.star13_0.toList.map Array.toList)

theorem center13_0_cover : ∀ a ∈ Finset.range (2^13), contained (2^0) a = true →
    ∃ j : Fin center13_0.length, a ∈ (center13_0.get j).toFinset := by
  native_decide

theorem center13_0_ind : ∀ j : Fin center13_0.length, ∀ a ∈ (center13_0.get j).toFinset,
    ∀ b ∈ (center13_0.get j).toFinset, a ≠ b → fastAP 13 (a &&& b) = false := by
  native_decide

theorem center13_0_len : center13_0.length ≤ 82 := by native_decide

theorem center13_0_bound (F : Finset Nat) (hv : Valid 13 F)
    (hm : ∀ a ∈ F, contained (2^0) a = true) : F.card ≤ 82 :=
  centered_of_cover 13 0 82 center13_0 center13_0_cover center13_0_ind center13_0_len F hv hm

def center13_1 : List (List Nat) := (ErdosReplay.star13_1.toList.map Array.toList)

theorem center13_1_cover : ∀ a ∈ Finset.range (2^13), contained (2^1) a = true →
    ∃ j : Fin center13_1.length, a ∈ (center13_1.get j).toFinset := by
  native_decide

theorem center13_1_ind : ∀ j : Fin center13_1.length, ∀ a ∈ (center13_1.get j).toFinset,
    ∀ b ∈ (center13_1.get j).toFinset, a ≠ b → fastAP 13 (a &&& b) = false := by
  native_decide

theorem center13_1_len : center13_1.length ≤ 82 := by native_decide

theorem center13_1_bound (F : Finset Nat) (hv : Valid 13 F)
    (hm : ∀ a ∈ F, contained (2^1) a = true) : F.card ≤ 82 :=
  centered_of_cover 13 1 82 center13_1 center13_1_cover center13_1_ind center13_1_len F hv hm

def center13_2 : List (List Nat) := (ErdosReplay.star13_2.toList.map Array.toList)

theorem center13_2_cover : ∀ a ∈ Finset.range (2^13), contained (2^2) a = true →
    ∃ j : Fin center13_2.length, a ∈ (center13_2.get j).toFinset := by
  native_decide

theorem center13_2_ind : ∀ j : Fin center13_2.length, ∀ a ∈ (center13_2.get j).toFinset,
    ∀ b ∈ (center13_2.get j).toFinset, a ≠ b → fastAP 13 (a &&& b) = false := by
  native_decide

theorem center13_2_len : center13_2.length ≤ 82 := by native_decide

theorem center13_2_bound (F : Finset Nat) (hv : Valid 13 F)
    (hm : ∀ a ∈ F, contained (2^2) a = true) : F.card ≤ 82 :=
  centered_of_cover 13 2 82 center13_2 center13_2_cover center13_2_ind center13_2_len F hv hm

def center13_3 : List (List Nat) := (ErdosReplay.star13_3.toList.map Array.toList)

theorem center13_3_cover : ∀ a ∈ Finset.range (2^13), contained (2^3) a = true →
    ∃ j : Fin center13_3.length, a ∈ (center13_3.get j).toFinset := by
  native_decide

theorem center13_3_ind : ∀ j : Fin center13_3.length, ∀ a ∈ (center13_3.get j).toFinset,
    ∀ b ∈ (center13_3.get j).toFinset, a ≠ b → fastAP 13 (a &&& b) = false := by
  native_decide

theorem center13_3_len : center13_3.length ≤ 82 := by native_decide

theorem center13_3_bound (F : Finset Nat) (hv : Valid 13 F)
    (hm : ∀ a ∈ F, contained (2^3) a = true) : F.card ≤ 82 :=
  centered_of_cover 13 3 82 center13_3 center13_3_cover center13_3_ind center13_3_len F hv hm

def center13_4 : List (List Nat) := (ErdosReplay.star13_4.toList.map Array.toList)

theorem center13_4_cover : ∀ a ∈ Finset.range (2^13), contained (2^4) a = true →
    ∃ j : Fin center13_4.length, a ∈ (center13_4.get j).toFinset := by
  native_decide

theorem center13_4_ind : ∀ j : Fin center13_4.length, ∀ a ∈ (center13_4.get j).toFinset,
    ∀ b ∈ (center13_4.get j).toFinset, a ≠ b → fastAP 13 (a &&& b) = false := by
  native_decide

theorem center13_4_len : center13_4.length ≤ 82 := by native_decide

theorem center13_4_bound (F : Finset Nat) (hv : Valid 13 F)
    (hm : ∀ a ∈ F, contained (2^4) a = true) : F.card ≤ 82 :=
  centered_of_cover 13 4 82 center13_4 center13_4_cover center13_4_ind center13_4_len F hv hm

def center13_5 : List (List Nat) := (ErdosReplay.star13_5.toList.map Array.toList)

theorem center13_5_cover : ∀ a ∈ Finset.range (2^13), contained (2^5) a = true →
    ∃ j : Fin center13_5.length, a ∈ (center13_5.get j).toFinset := by
  native_decide

theorem center13_5_ind : ∀ j : Fin center13_5.length, ∀ a ∈ (center13_5.get j).toFinset,
    ∀ b ∈ (center13_5.get j).toFinset, a ≠ b → fastAP 13 (a &&& b) = false := by
  native_decide

theorem center13_5_len : center13_5.length ≤ 82 := by native_decide

theorem center13_5_bound (F : Finset Nat) (hv : Valid 13 F)
    (hm : ∀ a ∈ F, contained (2^5) a = true) : F.card ≤ 82 :=
  centered_of_cover 13 5 82 center13_5 center13_5_cover center13_5_ind center13_5_len F hv hm

def center13_6 : List (List Nat) := (ErdosReplay.star13_6.toList.map Array.toList)

theorem center13_6_cover : ∀ a ∈ Finset.range (2^13), contained (2^6) a = true →
    ∃ j : Fin center13_6.length, a ∈ (center13_6.get j).toFinset := by
  native_decide

theorem center13_6_ind : ∀ j : Fin center13_6.length, ∀ a ∈ (center13_6.get j).toFinset,
    ∀ b ∈ (center13_6.get j).toFinset, a ≠ b → fastAP 13 (a &&& b) = false := by
  native_decide

theorem center13_6_len : center13_6.length ≤ 82 := by native_decide

theorem center13_6_bound (F : Finset Nat) (hv : Valid 13 F)
    (hm : ∀ a ∈ F, contained (2^6) a = true) : F.card ≤ 82 :=
  centered_of_cover 13 6 82 center13_6 center13_6_cover center13_6_ind center13_6_len F hv hm

def center13_7 : List (List Nat) := (ErdosReplay.star13_7.toList.map Array.toList)

theorem center13_7_cover : ∀ a ∈ Finset.range (2^13), contained (2^7) a = true →
    ∃ j : Fin center13_7.length, a ∈ (center13_7.get j).toFinset := by
  native_decide

theorem center13_7_ind : ∀ j : Fin center13_7.length, ∀ a ∈ (center13_7.get j).toFinset,
    ∀ b ∈ (center13_7.get j).toFinset, a ≠ b → fastAP 13 (a &&& b) = false := by
  native_decide

theorem center13_7_len : center13_7.length ≤ 82 := by native_decide

theorem center13_7_bound (F : Finset Nat) (hv : Valid 13 F)
    (hm : ∀ a ∈ F, contained (2^7) a = true) : F.card ≤ 82 :=
  centered_of_cover 13 7 82 center13_7 center13_7_cover center13_7_ind center13_7_len F hv hm

def center13_8 : List (List Nat) := (ErdosReplay.star13_8.toList.map Array.toList)

theorem center13_8_cover : ∀ a ∈ Finset.range (2^13), contained (2^8) a = true →
    ∃ j : Fin center13_8.length, a ∈ (center13_8.get j).toFinset := by
  native_decide

theorem center13_8_ind : ∀ j : Fin center13_8.length, ∀ a ∈ (center13_8.get j).toFinset,
    ∀ b ∈ (center13_8.get j).toFinset, a ≠ b → fastAP 13 (a &&& b) = false := by
  native_decide

theorem center13_8_len : center13_8.length ≤ 82 := by native_decide

theorem center13_8_bound (F : Finset Nat) (hv : Valid 13 F)
    (hm : ∀ a ∈ F, contained (2^8) a = true) : F.card ≤ 82 :=
  centered_of_cover 13 8 82 center13_8 center13_8_cover center13_8_ind center13_8_len F hv hm

def center13_9 : List (List Nat) := (ErdosReplay.star13_9.toList.map Array.toList)

theorem center13_9_cover : ∀ a ∈ Finset.range (2^13), contained (2^9) a = true →
    ∃ j : Fin center13_9.length, a ∈ (center13_9.get j).toFinset := by
  native_decide

theorem center13_9_ind : ∀ j : Fin center13_9.length, ∀ a ∈ (center13_9.get j).toFinset,
    ∀ b ∈ (center13_9.get j).toFinset, a ≠ b → fastAP 13 (a &&& b) = false := by
  native_decide

theorem center13_9_len : center13_9.length ≤ 82 := by native_decide

theorem center13_9_bound (F : Finset Nat) (hv : Valid 13 F)
    (hm : ∀ a ∈ F, contained (2^9) a = true) : F.card ≤ 82 :=
  centered_of_cover 13 9 82 center13_9 center13_9_cover center13_9_ind center13_9_len F hv hm

def center13_10 : List (List Nat) := (ErdosReplay.star13_10.toList.map Array.toList)

theorem center13_10_cover : ∀ a ∈ Finset.range (2^13), contained (2^10) a = true →
    ∃ j : Fin center13_10.length, a ∈ (center13_10.get j).toFinset := by
  native_decide

theorem center13_10_ind : ∀ j : Fin center13_10.length, ∀ a ∈ (center13_10.get j).toFinset,
    ∀ b ∈ (center13_10.get j).toFinset, a ≠ b → fastAP 13 (a &&& b) = false := by
  native_decide

theorem center13_10_len : center13_10.length ≤ 82 := by native_decide

theorem center13_10_bound (F : Finset Nat) (hv : Valid 13 F)
    (hm : ∀ a ∈ F, contained (2^10) a = true) : F.card ≤ 82 :=
  centered_of_cover 13 10 82 center13_10 center13_10_cover center13_10_ind center13_10_len F hv hm

def center13_11 : List (List Nat) := (ErdosReplay.star13_11.toList.map Array.toList)

theorem center13_11_cover : ∀ a ∈ Finset.range (2^13), contained (2^11) a = true →
    ∃ j : Fin center13_11.length, a ∈ (center13_11.get j).toFinset := by
  native_decide

theorem center13_11_ind : ∀ j : Fin center13_11.length, ∀ a ∈ (center13_11.get j).toFinset,
    ∀ b ∈ (center13_11.get j).toFinset, a ≠ b → fastAP 13 (a &&& b) = false := by
  native_decide

theorem center13_11_len : center13_11.length ≤ 82 := by native_decide

theorem center13_11_bound (F : Finset Nat) (hv : Valid 13 F)
    (hm : ∀ a ∈ F, contained (2^11) a = true) : F.card ≤ 82 :=
  centered_of_cover 13 11 82 center13_11 center13_11_cover center13_11_ind center13_11_len F hv hm

def center13_12 : List (List Nat) := (ErdosReplay.star13_12.toList.map Array.toList)

theorem center13_12_cover : ∀ a ∈ Finset.range (2^13), contained (2^12) a = true →
    ∃ j : Fin center13_12.length, a ∈ (center13_12.get j).toFinset := by
  native_decide

theorem center13_12_ind : ∀ j : Fin center13_12.length, ∀ a ∈ (center13_12.get j).toFinset,
    ∀ b ∈ (center13_12.get j).toFinset, a ≠ b → fastAP 13 (a &&& b) = false := by
  native_decide

theorem center13_12_len : center13_12.length ≤ 82 := by native_decide

theorem center13_12_bound (F : Finset Nat) (hv : Valid 13 F)
    (hm : ∀ a ∈ F, contained (2^12) a = true) : F.card ≤ 82 :=
  centered_of_cover 13 12 82 center13_12 center13_12_cover center13_12_ind center13_12_len F hv hm

/-- Intended discharge of the `star` field for n=13. -/
theorem star13_bound (F : Finset Nat) (hv : Valid 13 F) (hs : Starred 13 F) : F.card ≤ 82 := by
  obtain ⟨m, hm⟩ := hs
  fin_cases m <;> first
    | exact center13_0_bound F hv hm
    | exact center13_1_bound F hv hm
    | exact center13_2_bound F hv hm
    | exact center13_3_bound F hv hm
    | exact center13_4_bound F hv hm
    | exact center13_5_bound F hv hm
    | exact center13_6_bound F hv hm
    | exact center13_7_bound F hv hm
    | exact center13_8_bound F hv hm
    | exact center13_9_bound F hv hm
    | exact center13_10_bound F hv hm
    | exact center13_11_bound F hv hm
    | exact center13_12_bound F hv hm

theorem apAgreement14 : ∀ a ∈ Finset.range (2^14), ErdosReplay.ap a = isAP 14 a := by
  native_decide

theorem sizeAgreement14 : ∀ a ∈ Finset.range (2^14), ErdosReplay.count a = setSize 14 a := by
  native_decide

def center14_0 : List (List Nat) := (ErdosReplay.star14_0.toList.map Array.toList)

theorem center14_0_cover : ∀ a ∈ Finset.range (2^14), contained (2^0) a = true →
    ∃ j : Fin center14_0.length, a ∈ (center14_0.get j).toFinset := by
  native_decide

theorem center14_0_ind : ∀ j : Fin center14_0.length, ∀ a ∈ (center14_0.get j).toFinset,
    ∀ b ∈ (center14_0.get j).toFinset, a ≠ b → fastAP 14 (a &&& b) = false := by
  native_decide

theorem center14_0_len : center14_0.length ≤ 95 := by native_decide

theorem center14_0_bound (F : Finset Nat) (hv : Valid 14 F)
    (hm : ∀ a ∈ F, contained (2^0) a = true) : F.card ≤ 95 :=
  centered_of_cover 14 0 95 center14_0 center14_0_cover center14_0_ind center14_0_len F hv hm

def center14_1 : List (List Nat) := (ErdosReplay.star14_1.toList.map Array.toList)

theorem center14_1_cover : ∀ a ∈ Finset.range (2^14), contained (2^1) a = true →
    ∃ j : Fin center14_1.length, a ∈ (center14_1.get j).toFinset := by
  native_decide

theorem center14_1_ind : ∀ j : Fin center14_1.length, ∀ a ∈ (center14_1.get j).toFinset,
    ∀ b ∈ (center14_1.get j).toFinset, a ≠ b → fastAP 14 (a &&& b) = false := by
  native_decide

theorem center14_1_len : center14_1.length ≤ 95 := by native_decide

theorem center14_1_bound (F : Finset Nat) (hv : Valid 14 F)
    (hm : ∀ a ∈ F, contained (2^1) a = true) : F.card ≤ 95 :=
  centered_of_cover 14 1 95 center14_1 center14_1_cover center14_1_ind center14_1_len F hv hm

def center14_2 : List (List Nat) := (ErdosReplay.star14_2.toList.map Array.toList)

theorem center14_2_cover : ∀ a ∈ Finset.range (2^14), contained (2^2) a = true →
    ∃ j : Fin center14_2.length, a ∈ (center14_2.get j).toFinset := by
  native_decide

theorem center14_2_ind : ∀ j : Fin center14_2.length, ∀ a ∈ (center14_2.get j).toFinset,
    ∀ b ∈ (center14_2.get j).toFinset, a ≠ b → fastAP 14 (a &&& b) = false := by
  native_decide

theorem center14_2_len : center14_2.length ≤ 95 := by native_decide

theorem center14_2_bound (F : Finset Nat) (hv : Valid 14 F)
    (hm : ∀ a ∈ F, contained (2^2) a = true) : F.card ≤ 95 :=
  centered_of_cover 14 2 95 center14_2 center14_2_cover center14_2_ind center14_2_len F hv hm

def center14_3 : List (List Nat) := (ErdosReplay.star14_3.toList.map Array.toList)

theorem center14_3_cover : ∀ a ∈ Finset.range (2^14), contained (2^3) a = true →
    ∃ j : Fin center14_3.length, a ∈ (center14_3.get j).toFinset := by
  native_decide

theorem center14_3_ind : ∀ j : Fin center14_3.length, ∀ a ∈ (center14_3.get j).toFinset,
    ∀ b ∈ (center14_3.get j).toFinset, a ≠ b → fastAP 14 (a &&& b) = false := by
  native_decide

theorem center14_3_len : center14_3.length ≤ 95 := by native_decide

theorem center14_3_bound (F : Finset Nat) (hv : Valid 14 F)
    (hm : ∀ a ∈ F, contained (2^3) a = true) : F.card ≤ 95 :=
  centered_of_cover 14 3 95 center14_3 center14_3_cover center14_3_ind center14_3_len F hv hm

def center14_4 : List (List Nat) := (ErdosReplay.star14_4.toList.map Array.toList)

theorem center14_4_cover : ∀ a ∈ Finset.range (2^14), contained (2^4) a = true →
    ∃ j : Fin center14_4.length, a ∈ (center14_4.get j).toFinset := by
  native_decide

theorem center14_4_ind : ∀ j : Fin center14_4.length, ∀ a ∈ (center14_4.get j).toFinset,
    ∀ b ∈ (center14_4.get j).toFinset, a ≠ b → fastAP 14 (a &&& b) = false := by
  native_decide

theorem center14_4_len : center14_4.length ≤ 95 := by native_decide

theorem center14_4_bound (F : Finset Nat) (hv : Valid 14 F)
    (hm : ∀ a ∈ F, contained (2^4) a = true) : F.card ≤ 95 :=
  centered_of_cover 14 4 95 center14_4 center14_4_cover center14_4_ind center14_4_len F hv hm

def center14_5 : List (List Nat) := (ErdosReplay.star14_5.toList.map Array.toList)

theorem center14_5_cover : ∀ a ∈ Finset.range (2^14), contained (2^5) a = true →
    ∃ j : Fin center14_5.length, a ∈ (center14_5.get j).toFinset := by
  native_decide

theorem center14_5_ind : ∀ j : Fin center14_5.length, ∀ a ∈ (center14_5.get j).toFinset,
    ∀ b ∈ (center14_5.get j).toFinset, a ≠ b → fastAP 14 (a &&& b) = false := by
  native_decide

theorem center14_5_len : center14_5.length ≤ 95 := by native_decide

theorem center14_5_bound (F : Finset Nat) (hv : Valid 14 F)
    (hm : ∀ a ∈ F, contained (2^5) a = true) : F.card ≤ 95 :=
  centered_of_cover 14 5 95 center14_5 center14_5_cover center14_5_ind center14_5_len F hv hm

def center14_6 : List (List Nat) := (ErdosReplay.star14_6.toList.map Array.toList)

theorem center14_6_cover : ∀ a ∈ Finset.range (2^14), contained (2^6) a = true →
    ∃ j : Fin center14_6.length, a ∈ (center14_6.get j).toFinset := by
  native_decide

theorem center14_6_ind : ∀ j : Fin center14_6.length, ∀ a ∈ (center14_6.get j).toFinset,
    ∀ b ∈ (center14_6.get j).toFinset, a ≠ b → fastAP 14 (a &&& b) = false := by
  native_decide

theorem center14_6_len : center14_6.length ≤ 95 := by native_decide

theorem center14_6_bound (F : Finset Nat) (hv : Valid 14 F)
    (hm : ∀ a ∈ F, contained (2^6) a = true) : F.card ≤ 95 :=
  centered_of_cover 14 6 95 center14_6 center14_6_cover center14_6_ind center14_6_len F hv hm

def center14_7 : List (List Nat) := (ErdosReplay.star14_7.toList.map Array.toList)

theorem center14_7_cover : ∀ a ∈ Finset.range (2^14), contained (2^7) a = true →
    ∃ j : Fin center14_7.length, a ∈ (center14_7.get j).toFinset := by
  native_decide

theorem center14_7_ind : ∀ j : Fin center14_7.length, ∀ a ∈ (center14_7.get j).toFinset,
    ∀ b ∈ (center14_7.get j).toFinset, a ≠ b → fastAP 14 (a &&& b) = false := by
  native_decide

theorem center14_7_len : center14_7.length ≤ 95 := by native_decide

theorem center14_7_bound (F : Finset Nat) (hv : Valid 14 F)
    (hm : ∀ a ∈ F, contained (2^7) a = true) : F.card ≤ 95 :=
  centered_of_cover 14 7 95 center14_7 center14_7_cover center14_7_ind center14_7_len F hv hm

def center14_8 : List (List Nat) := (ErdosReplay.star14_8.toList.map Array.toList)

theorem center14_8_cover : ∀ a ∈ Finset.range (2^14), contained (2^8) a = true →
    ∃ j : Fin center14_8.length, a ∈ (center14_8.get j).toFinset := by
  native_decide

theorem center14_8_ind : ∀ j : Fin center14_8.length, ∀ a ∈ (center14_8.get j).toFinset,
    ∀ b ∈ (center14_8.get j).toFinset, a ≠ b → fastAP 14 (a &&& b) = false := by
  native_decide

theorem center14_8_len : center14_8.length ≤ 95 := by native_decide

theorem center14_8_bound (F : Finset Nat) (hv : Valid 14 F)
    (hm : ∀ a ∈ F, contained (2^8) a = true) : F.card ≤ 95 :=
  centered_of_cover 14 8 95 center14_8 center14_8_cover center14_8_ind center14_8_len F hv hm

def center14_9 : List (List Nat) := (ErdosReplay.star14_9.toList.map Array.toList)

theorem center14_9_cover : ∀ a ∈ Finset.range (2^14), contained (2^9) a = true →
    ∃ j : Fin center14_9.length, a ∈ (center14_9.get j).toFinset := by
  native_decide

theorem center14_9_ind : ∀ j : Fin center14_9.length, ∀ a ∈ (center14_9.get j).toFinset,
    ∀ b ∈ (center14_9.get j).toFinset, a ≠ b → fastAP 14 (a &&& b) = false := by
  native_decide

theorem center14_9_len : center14_9.length ≤ 95 := by native_decide

theorem center14_9_bound (F : Finset Nat) (hv : Valid 14 F)
    (hm : ∀ a ∈ F, contained (2^9) a = true) : F.card ≤ 95 :=
  centered_of_cover 14 9 95 center14_9 center14_9_cover center14_9_ind center14_9_len F hv hm

def center14_10 : List (List Nat) := (ErdosReplay.star14_10.toList.map Array.toList)

theorem center14_10_cover : ∀ a ∈ Finset.range (2^14), contained (2^10) a = true →
    ∃ j : Fin center14_10.length, a ∈ (center14_10.get j).toFinset := by
  native_decide

theorem center14_10_ind : ∀ j : Fin center14_10.length, ∀ a ∈ (center14_10.get j).toFinset,
    ∀ b ∈ (center14_10.get j).toFinset, a ≠ b → fastAP 14 (a &&& b) = false := by
  native_decide

theorem center14_10_len : center14_10.length ≤ 95 := by native_decide

theorem center14_10_bound (F : Finset Nat) (hv : Valid 14 F)
    (hm : ∀ a ∈ F, contained (2^10) a = true) : F.card ≤ 95 :=
  centered_of_cover 14 10 95 center14_10 center14_10_cover center14_10_ind center14_10_len F hv hm

def center14_11 : List (List Nat) := (ErdosReplay.star14_11.toList.map Array.toList)

theorem center14_11_cover : ∀ a ∈ Finset.range (2^14), contained (2^11) a = true →
    ∃ j : Fin center14_11.length, a ∈ (center14_11.get j).toFinset := by
  native_decide

theorem center14_11_ind : ∀ j : Fin center14_11.length, ∀ a ∈ (center14_11.get j).toFinset,
    ∀ b ∈ (center14_11.get j).toFinset, a ≠ b → fastAP 14 (a &&& b) = false := by
  native_decide

theorem center14_11_len : center14_11.length ≤ 95 := by native_decide

theorem center14_11_bound (F : Finset Nat) (hv : Valid 14 F)
    (hm : ∀ a ∈ F, contained (2^11) a = true) : F.card ≤ 95 :=
  centered_of_cover 14 11 95 center14_11 center14_11_cover center14_11_ind center14_11_len F hv hm

def center14_12 : List (List Nat) := (ErdosReplay.star14_12.toList.map Array.toList)

theorem center14_12_cover : ∀ a ∈ Finset.range (2^14), contained (2^12) a = true →
    ∃ j : Fin center14_12.length, a ∈ (center14_12.get j).toFinset := by
  native_decide

theorem center14_12_ind : ∀ j : Fin center14_12.length, ∀ a ∈ (center14_12.get j).toFinset,
    ∀ b ∈ (center14_12.get j).toFinset, a ≠ b → fastAP 14 (a &&& b) = false := by
  native_decide

theorem center14_12_len : center14_12.length ≤ 95 := by native_decide

theorem center14_12_bound (F : Finset Nat) (hv : Valid 14 F)
    (hm : ∀ a ∈ F, contained (2^12) a = true) : F.card ≤ 95 :=
  centered_of_cover 14 12 95 center14_12 center14_12_cover center14_12_ind center14_12_len F hv hm

def center14_13 : List (List Nat) := (ErdosReplay.star14_13.toList.map Array.toList)

theorem center14_13_cover : ∀ a ∈ Finset.range (2^14), contained (2^13) a = true →
    ∃ j : Fin center14_13.length, a ∈ (center14_13.get j).toFinset := by
  native_decide

theorem center14_13_ind : ∀ j : Fin center14_13.length, ∀ a ∈ (center14_13.get j).toFinset,
    ∀ b ∈ (center14_13.get j).toFinset, a ≠ b → fastAP 14 (a &&& b) = false := by
  native_decide

theorem center14_13_len : center14_13.length ≤ 95 := by native_decide

theorem center14_13_bound (F : Finset Nat) (hv : Valid 14 F)
    (hm : ∀ a ∈ F, contained (2^13) a = true) : F.card ≤ 95 :=
  centered_of_cover 14 13 95 center14_13 center14_13_cover center14_13_ind center14_13_len F hv hm

/-- Intended discharge of the `star` field for n=14. -/
theorem star14_bound (F : Finset Nat) (hv : Valid 14 F) (hs : Starred 14 F) : F.card ≤ 95 := by
  obtain ⟨m, hm⟩ := hs
  fin_cases m <;> first
    | exact center14_0_bound F hv hm
    | exact center14_1_bound F hv hm
    | exact center14_2_bound F hv hm
    | exact center14_3_bound F hv hm
    | exact center14_4_bound F hv hm
    | exact center14_5_bound F hv hm
    | exact center14_6_bound F hv hm
    | exact center14_7_bound F hv hm
    | exact center14_8_bound F hv hm
    | exact center14_9_bound F hv hm
    | exact center14_10_bound F hv hm
    | exact center14_11_bound F hv hm
    | exact center14_12_bound F hv hm
    | exact center14_13_bound F hv hm

end ErdosReplay.StarBridge

#print axioms ErdosReplay.StarBridge.star13_bound
#print axioms ErdosReplay.StarBridge.star14_bound
