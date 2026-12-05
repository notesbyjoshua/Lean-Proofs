import Optional.RowSubstitution

open scoped BigOperators

namespace Erdos272

def incidence (s t : Nat) : Int := if contained t s then 1 else 0

def fullFeatures (n : Nat) : List Nat :=
  0 :: ([1, 2, 3, 4, 6, 7, 8, 11, 12, 14].flatMap (apMasks n))

def fullExpansionCheck (n a d h : Nat) : Bool :=
  if 0 < d ∧ a + 2*h*d < n then
    (fullFeatures n).all fun t => decide (
      incidence (apMask a d (2*h+1)) t =
        incidence (apMask a d (2*h)) t +
        incidence (apMask (a+d) d (2*h)) t -
        incidence (apMask (a+d) d (2*h-1)) t +
        incidence (apMask a (h*d) 3) t -
        incidence (apMask a (h*d) 2) t -
        incidence (apMask (a+h*d) (h*d) 2) t +
        incidence (2^(a+h*d)) t)
  else true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fullExpansion13_check :
    ([2,4] : List Nat).all (fun h => (List.range 13).all (fun a =>
      (List.range 14).all (fun d => fullExpansionCheck 13 a d h))) = true := by
  native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fullExpansion14_check :
    ([2,4] : List Nat).all (fun h => (List.range 14).all (fun a =>
      (List.range 15).all (fun d => fullExpansionCheck 14 a d h))) = true := by
  native_decide

def expansionCoefficient (a d h b : Nat) : Int :=
  (if b = apMask a d (2*h) then 1 else 0) +
  (if b = apMask (a+d) d (2*h) then 1 else 0) -
  (if b = apMask (a+d) d (2*h-1) then 1 else 0) +
  (if b = apMask a (h*d) 3 then 1 else 0) -
  (if b = apMask a (h*d) 2 then 1 else 0) -
  (if b = apMask (a+h*d) (h*d) 2 then 1 else 0) +
  (if b = 2^(a+h*d) then 1 else 0)

private def expansionScan (n : Nat) : Bool :=
  let features := (fullFeatures n).toFinset
  [2,4].all fun h => (List.range n).all fun a => (List.range (n+1)).all fun d =>
    if 0 < d ∧ a + 2*h*d < n then
      (fullFeatures n).all fun t => decide
        (incidence (apMask a d (2*h+1)) t =
          ∑ b ∈ features, expansionCoefficient a d h b * incidence b t)
    else true

private theorem expansion_of_scan {n a d h t : Nat}
    (hscan : expansionScan n = true) (hh : h = 2 ∨ h = 4)
    (hd : 0 < d) (hbound : a + 2*h*d < n) (ht : t ∈ (fullFeatures n).toFinset) :
    incidenceRow (apMask a d (2*h+1)) t =
      ∑ b ∈ (fullFeatures n).toFinset, (expansionCoefficient a d h b : ℝ) * incidenceRow b t := by
  have ha : a < n := by omega
  have hdn : d < n+1 := by
    rcases hh with rfl | rfl <;> simp only [show 2*2 = 4 by decide, show 2*4 = 8 by decide] at hbound <;>
      omega
  simp only [expansionScan, List.all_eq_true] at hscan
  have he := hscan h (by simpa using hh) a (List.mem_range.mpr ha) d (List.mem_range.mpr hdn)
  have hgood : 0 < d ∧ a + 2*h*d < n := ⟨hd, hbound⟩
  simp only [if_pos hgood, List.all_eq_true, decide_eq_true_eq] at he
  have he := he t (List.mem_toFinset.mp ht)
  have hcast (s : Nat) : (incidence s t : ℝ) = incidenceRow s t := by
    by_cases hh : contained t s <;> simp [incidence, incidenceRow, hh]
  simpa only [Int.cast_sum, Int.cast_mul, hcast] using congrArg (fun x : Int => (x : ℝ)) he

set_option maxHeartbeats 0 in
private theorem expansionScan13 : expansionScan 13 = true := by native_decide

set_option maxHeartbeats 0 in
private theorem expansionScan14 : expansionScan 14 = true := by native_decide

theorem expansion_in_feature_coordinates {n a d h t : Nat}
    (hn : n = 13 ∨ n = 14) (hh : h = 2 ∨ h = 4)
    (hd : 0 < d) (hbound : a + 2*h*d < n) (ht : t ∈ (fullFeatures n).toFinset) :
    incidenceRow (apMask a d (2*h+1)) t =
      ∑ b ∈ (fullFeatures n).toFinset, (expansionCoefficient a d h b : ℝ) * incidenceRow b t := by
  rcases hn with rfl | rfl
  · exact expansion_of_scan expansionScan13 hh hd hbound ht
  · exact expansion_of_scan expansionScan14 hh hd hbound ht

end Erdos272
