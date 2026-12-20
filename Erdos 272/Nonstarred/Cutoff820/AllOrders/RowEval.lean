import Nonstarred.Cutoff820.AllOrders.RowCorrection

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber.Contact
open Finset

variable {m b j N : ℕ}

def factors (m z : ℕ) :=
  (List.range z).filter (fun p => decide (p.Prime ∧ p ∣ m))

def others (b p : ℕ) :=
  (factors b (b+1)).filter (fun q => decide (q ≠ p))

theorem factors_eq (hm : 0 < m) (z : ℕ) :
    (factors m z).toFinset = m.primeFactors.filter (fun p => p < z) := by
  ext p
  simp only [factors,List.mem_toFinset,List.mem_filter,List.mem_range,decide_eq_true_eq,
    mem_filter,Nat.mem_primeFactors]
  exact ⟨fun h => ⟨⟨h.2.1,h.2.2,hm.ne'⟩,h.1⟩,fun h => ⟨h.2,h.1.1,h.1.2.1⟩⟩

theorem others_eq (hb : 0 < b) (p : ℕ) :
    (others b p).toFinset = b.primeFactors.erase p := by
  ext q
  simp only [others,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,mem_erase]
  rw [← List.mem_toFinset,factors_eq hb,mem_filter]
  exact ⟨fun h => ⟨h.2,h.1.1⟩,fun h =>
    ⟨⟨h.2,Nat.lt_succ_of_le (Nat.le_of_dvd hb (Nat.dvd_of_mem_primeFactors h.2))⟩,h.1⟩⟩

theorem factors_unique (m z : ℕ) : (factors m z).Nodup :=
  List.nodup_range.filter _

theorem others_unique (b p : ℕ) : (others b p).Nodup :=
  (factors_unique _ _).filter _

def computeTerm (v : Option ℕ) (j m b : ℕ) :=
  let R := (factors m b.minFac).length
  let S := others b m.minFac
  let deduction := if ¬ b.minFac ∣ m/b ∧ 0 < (others b b.minFac).length then j else 0
  let tail := match v with
    | none => 2*j*S.length
    | some n => (S.map (fun p => min (2*j) ((n-m)*(b/p)/m))).sum
  j*R + tail - ((Scaled.data 10 b).2 + deduction)

theorem compute_term (hm : 0 < m) (hb : 2 ≤ b) (hu : b ≤ 420) (v : Option ℕ) (j : ℕ) :
    computeTerm v j m b = term v j m b := by
  have hp : 0 < b := by omega
  have hf : fullFactor m b ↔ ¬ b.minFac ∣ m/b ∧ 0 < (others b b.minFac).length := by
    rw [fullFactor,← card_pos,← others_eq hp,List.toFinset_card_of_nodup (others_unique _ _)]
  cases v <;> simp only [term,computeTerm,hf,Scaled.data_eq 10 b hp (by norm_num; omega)
    (by omega),← factors_eq hm,← others_eq hp,List.toFinset_card_of_nodup (factors_unique _ _),
    List.toFinset_card_of_nodup (others_unique _ _),List.sum_toFinset _ (others_unique _ _)]

theorem index_bounds : indices.all (fun b => decide (2 ≤ b ∧ b ≤ 420)) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem index_unique : indices.Nodup := by decide +kernel

def valueAt (v : Option ℕ) (j m : ℕ) :=
  (indices.map fun b => if b ∣ m then computeTerm v j m b else 0).sum

theorem value_eq (v : Option ℕ) (j : ℕ) (hm : 1 ≤ m) :
    valueAt v j m = shortSum v j m := by
  have hb (b : ℕ) (h : b ∈ indices) : 2 ≤ b ∧ b ≤ 420 :=
    of_decide_eq_true (List.all_eq_true.mp index_bounds b h)
  have he : ((Icc 2 m).filter fun b => b ∣ m).filter (fun b => b ∈ indices) =
      indices.toFinset.filter (fun b => b ∣ m) := by
    ext b
    simp only [mem_filter,mem_Icc,List.mem_toFinset]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨⟨(hb b h.1).1,Nat.le_of_dvd hm h.2⟩,h.2⟩,h.1⟩⟩
  rw [shortSum,he,valueAt,← List.sum_toFinset _ index_unique,← sum_filter]
  apply sum_congr rfl
  intro b h
  obtain ⟨hl,hu⟩ := hb b (List.mem_toFinset.mp (mem_filter.mp h).1)
  exact compute_term hm hl hu v j

def excessAt (N j v : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => excessAt N j v i + (valueAt (regime N) j (i+1) - v)*(if 2*(i+1) < N then 2 else 1)

theorem excess_sum (N j v z : ℕ) :
    excessAt N j v z =
      ∑ m ∈ Ico 1 (z+1), (shortSum (regime N) j m-v)*(if 2*m < N then 2 else 1) := by
  induction z with
  | zero => simp [excessAt]
  | succ z ih =>
    rw [excessAt,ih,sum_Ico_succ_top (by omega : 1 ≤ z+1),value_eq _ _ (by omega : 1 ≤ z+1)]

theorem excess_eq (hN : 1 ≤ N) (j v : ℕ) : excessAt N j v (N-1) = excess N j v := by
  rw [excess_sum,Nat.sub_add_cancel hN,excess]

#print axioms factors_eq
#print axioms others_eq
#print axioms compute_term
#print axioms index_bounds
#print axioms index_unique
#print axioms value_eq
#print axioms excess_eq
end Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber.Contact
