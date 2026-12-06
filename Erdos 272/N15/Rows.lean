import N15.Kernel
import Optional.RowSubstitution

open scoped BigOperators

namespace Erdos272.N15

def expansionTerms (a d h : Nat) : List (Nat × Int) :=
  let c := a + h*d
  [(apMask a d (2*h), 1), (apMask (a+d) d (2*h), 1), (apMask (a+d) d (2*h-1), -1),
   (apMask a (h*d) 3, 1), (apMask a (h*d) 2, -1), (apMask c (h*d) 2, -1), (apMask c 1 1, 1)]

private def features : List Nat := positiveFeatures ++ negativeFeatures

private def entry (a t : Nat) : Int := if contained t a then 1 else 0

private def expansionInt (a d h t : Nat) : Int :=
  ((expansionTerms a d h).map fun p => p.2 * entry p.1 t).sum

private theorem expansionCheck : ∀ a d : Fin 15, ∀ h : Fin 5,
    (h.val = 2 ∨ h.val = 4) → 0 < d.val → a.val + 2*h.val*d.val < 15 →
    (∀ p ∈ expansionTerms a.val d.val h.val, p.1 ∈ features) ∧
      ∀ t ∈ features, entry (apMask a.val d.val (2*h.val+1)) t = expansionInt a.val d.val h.val t := by
  native_decide

private theorem expansion_of_check {a d h : Nat} (hh : h = 2 ∨ h = 4) (hd : 0 < d)
    (hb : a + 2*h*d < 15) :
    (∀ p ∈ expansionTerms a d h, p.1 ∈ features) ∧
      ∀ t ∈ features, entry (apMask a d (2*h+1)) t = expansionInt a d h t := by
  have hh' : 1 ≤ 2*h := by rcases hh with rfl | rfl <;> decide
  have hle : d ≤ 2*h*d := by simpa using Nat.mul_le_mul_right d hh'
  exact expansionCheck ⟨a, by omega⟩ ⟨d, by omega⟩ ⟨h, by omega⟩ hh hd hb

theorem expansion_terms_in_features {a d h : Nat} (hh : h = 2 ∨ h = 4) (hd : 0 < d)
    (hb : a + 2*h*d < 15) {p : Nat × Int} (hp : p ∈ expansionTerms a d h) :
    p.1 ∈ positiveFeatures ++ negativeFeatures :=
  (expansion_of_check hh hd hb).1 p hp

theorem ap_row_expansion {a d h t : Nat} (hh : h = 2 ∨ h = 4) (hd : 0 < d)
    (hb : a + 2*h*d < 15) (ht : t ∈ positiveFeatures ++ negativeFeatures) :
    incidenceRow (apMask a d (2*h+1)) t =
      ((expansionTerms a d h).map fun p => (p.2 : ℝ) * incidenceRow p.1 t).sum := by
  have cast_entry (z : Nat) : (entry z t : ℝ) = incidenceRow z t := by
    by_cases h : contained t z <;> simp [entry, incidenceRow, h]
  have he := congrArg (fun z : Int => (z : ℝ)) ((expansion_of_check hh hd hb).2 t ht)
  simpa only [expansionInt, Int.cast_list_sum, List.map_map, Function.comp_def, Int.cast_mul, cast_entry] using he

theorem uniquely_contributing_feature_mem (F B : Finset Nat) (w : Nat → ℝ) (e : Nat → Nat → ℝ)
    (hrows : ∀ s ∈ F, ∀ t ∈ B, incidenceRow s t = ∑ b ∈ B, e s b * incidenceRow b t)
    (hdep : ∀ t ∈ B, ∑ s ∈ F, w s * incidenceRow s t = 0)
    {a b : Nat} (ha : a ∈ F) (hb : b ∈ B)
    (hdiag : ∀ s ∈ F, s ∈ B → e s b = if s = b then 1 else 0)
    (hnonzero : w a * e a b ≠ 0)
    (hunique : ∀ s ∈ F, s ∉ B → s ≠ a → w s * e s b = 0) : b ∈ F := by
  classical
  by_contra hmissing
  have hsum := (substituted_dependence_iff F B w e hrows).mp hdep b hb
  have hoff (s : Nat) (hs : s ∈ F) (hne : s ≠ a) : w s * e s b = 0 := by
    by_cases hsb : s ∈ B
    · have hne : s ≠ b := fun he => hmissing (he ▸ hs)
      rw [hdiag s hs hsb, if_neg hne, mul_zero]
    · exact hunique s hs hsb hne
  rw [Finset.sum_eq_single a hoff (fun h => (h ha).elim)] at hsum
  exact hnonzero hsum

end Erdos272.N15

#print axioms Erdos272.N15.ap_row_expansion

#print axioms Erdos272.N15.uniquely_contributing_feature_mem
