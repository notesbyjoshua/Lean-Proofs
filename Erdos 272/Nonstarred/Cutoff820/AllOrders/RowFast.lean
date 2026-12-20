import Nonstarred.Cutoff820.AllOrders.RowEval
import Nonstarred.Cutoff820.AllOrders.FiberHeaders

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber.Batch
open Contact

structure Info where
  b : ℕ
  p : ℕ
  phi : ℕ
  smaller : List ℕ
  primes : List ℕ
  rest : List ℕ
  deriving DecidableEq

def below (p : ℕ) := (List.range p).filter (fun q => decide q.Prime)

def prepare (b : ℕ) : Info :=
  ⟨b,b.minFac,(Scaled.data 10 b).2,below b.minFac,factors b (b+1),others b b.minFac⟩

def rank (m : ℕ) (ps : List ℕ) :=
  (ps.filter (fun p => Nat.beq (m % p) 0)).length

theorem rank_eq (m z : ℕ) : rank m (below z) = (factors m z).length := by
  unfold rank below factors
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro p _
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true,Nat.beq_eq,decide_eq_true_eq,Nat.dvd_iff_mod_eq_zero,and_comm]

/-- For b dividing m, whether the first prime of m is removed from
the factors of b is determined by the rank alone. -/
theorem erase_eq {m b : ℕ} (hm : 1 ≤ m) (hb : 2 ≤ b) (hd : b ∣ m) :
    (if (factors m b.minFac).length = 0 then others b b.minFac
     else factors b (b+1)) = others b m.minFac := by
  have hm' := Nat.le_of_dvd hm hd
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  have he := Nat.minFac_le_of_dvd (Nat.minFac_prime (show b ≠ 1 by omega)).two_le
    ((Nat.minFac_dvd b).trans hd)
  rcases eq_or_lt_of_le he with h|h
  · have hn : (factors m b.minFac).length = 0 := by
      rw [← List.toFinset_card_of_nodup (factors_unique _ _),factors_eq hm,
        Finset.card_eq_zero]
      apply Finset.eq_empty_of_forall_not_mem
      intro p hq
      obtain ⟨ht,hl⟩ := Finset.mem_filter.mp hq
      have := Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors ht).two_le
        (Nat.dvd_of_mem_primeFactors ht)
      omega
    rw [if_pos hn,h]
  have hn : m.minFac ∈ factors m b.minFac := by
    rw [← List.mem_toFinset,factors_eq hm,Finset.mem_filter]
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp,Nat.minFac_dvd _,by omega⟩,h⟩
  have hne : (factors m b.minFac).length ≠ 0 := by
    intro heq
    rw [List.length_eq_zero_iff.mp heq] at hn
    exact List.not_mem_nil hn
  rw [if_neg hne,others]
  symm
  apply List.filter_eq_self.mpr
  intro p ht
  apply decide_eq_true
  intro eq
  subst p
  rw [← List.mem_toFinset,factors_eq (by omega : 0 < b),Finset.mem_filter] at ht
  exact (not_le.mpr h) (Nat.minFac_le_of_dvd hp.two_le (Nat.dvd_of_mem_primeFactors ht.1))

def cost (v : Option ℕ) (j m : ℕ) (i : Info) :=
  let r := rank m i.smaller
  let s := if r = 0 then i.rest else i.primes
  let deduction := if ¬ i.p ∣ m/i.b ∧ 0 < i.rest.length then j else 0
  let tail := match v with
    | none => 2*j*s.length
    | some n => (s.map (fun p => min (2*j) ((n-m)*(i.b/p)/m))).sum
  j*r + tail - (i.phi + deduction)

theorem cost_eq {m b : ℕ} (hm : 1 ≤ m) (hb : 2 ≤ b) (hd : b ∣ m)
    (v : Option ℕ) (j : ℕ) : cost v j m (prepare b) = computeTerm v j m b := by
  simp only [cost,prepare,rank_eq,erase_eq hm hb hd,computeTerm]

def evaluate (v : Option ℕ) (j m : ℕ) : List Info → ℕ
  | [] => 0
  | i::xs =>
    if Nat.beq (m % i.b) 0 then cost v j m i + evaluate v j m xs else evaluate v j m xs

theorem evaluate_eq {m : ℕ} (hm : 1 ≤ m) (v : Option ℕ) (j : ℕ) (xs : List ℕ)
    (hx : ∀ b ∈ xs, 2 ≤ b) :
    evaluate v j m (xs.map prepare) =
      (xs.map fun b => if b ∣ m then computeTerm v j m b else 0).sum := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    have hb := hx b (List.mem_cons_self ..)
    have ht := ih (fun a ha => hx a (List.mem_cons_of_mem _ ha))
    simp only [List.map_cons,List.sum_cons,evaluate,ht,Nat.beq_eq]
    change (if m % b = 0 then cost v j m (prepare b) + _ else _) = _
    by_cases hd : b ∣ m
    · rw [if_pos (Nat.mod_eq_zero_of_dvd hd),if_pos hd,cost_eq hm hb hd]
    rw [if_neg (mt Nat.dvd_of_mod_eq_zero hd),if_neg hd,zero_add]

def agrees (xs : List Info) (v : Option ℕ) (j : ℕ) (f : ℕ → ℕ) (m : ℕ) :=
  Nat.beq (f m) (evaluate v j m xs)

def Valid (v : Option ℕ) (j top : ℕ) (f : ℕ → ℕ) :=
  ∀ m, 1 ≤ m → m ≤ top → f m = valueAt v j m

theorem validate {xs : List Info} {v : Option ℕ} {j top : ℕ} {f : ℕ → ℕ}
    (he : xs = indices.map prepare) (h : every (agrees xs v j f) 1 top) :
    Valid v j top f := by
  intro m hl hu
  have hv := every_sound h hl (by omega)
  unfold agrees at hv
  rw [he,evaluate_eq hl _ _ _ (fun b hb =>
    (of_decide_eq_true (List.all_eq_true.mp index_bounds b hb)).1)] at hv
  exact Nat.eq_of_beq_eq_true hv

theorem combine {f : ℕ → Bool} {l a b : ℕ} (ha : every f l a) (hb : every f (l+a) b) :
    every f l (a+b) := by
  apply every_complete
  intro n hl hu
  by_cases hh : n < l+a
  · exact every_sound ha hl hh
  exact every_sound hb (by omega) (by omega)

def contribution (f : ℕ → ℕ) (N v m : ℕ) :=
  Nat.mul (Nat.sub (f m) v) (if 2*m < N then 2 else 1)

def partialSum (f : ℕ → ℕ) (N v l : ℕ) : ℕ → ℕ
  | 0 => 0
  | a+1 => Nat.add (partialSum f N v l a) (contribution f N v (l+a+1))

theorem add_blocks {f : ℕ → ℕ} {N v l a b x y : ℕ}
    (ha : partialSum f N v l a = x) (hb : partialSum f N v (l+a) b = y) :
    partialSum f N v l (a+b) = x+y := by
  subst x y
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [← Nat.add_assoc,partialSum,partialSum f N v (l+a),ih,Nat.add_assoc l a b]
    exact (Nat.add_assoc _ _ _)

theorem excess_from {f : ℕ → ℕ} {N j top v y : ℕ} (hf : Valid (regime N) j top f)
    (hl : 1 ≤ N) (hu : N-1 ≤ top) (he : partialSum f N v 0 (N-1) = y) :
    excess N j v = y := by
  rw [← excess_eq hl,← he]
  suffices ∀ a, a ≤ top → excessAt N j v a = partialSum f N v 0 a from this _ hu
  intro a
  induction a with
  | zero => intro; rfl
  | succ a ih =>
    intro ha
    simp only [excessAt,partialSum,ih (by omega),contribution,Nat.zero_add,hf _ (by omega) ha]
    <;> rfl

#print axioms rank_eq
#print axioms erase_eq
#print axioms cost_eq
#print axioms evaluate_eq
#print axioms validate
#print axioms combine
#print axioms add_blocks
#print axioms excess_from
end Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber.Batch
