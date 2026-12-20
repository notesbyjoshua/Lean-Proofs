import Nonstarred.Cutoff820.AllOrders.Selection
import Nonstarred.Cutoff820.AllOrders.Packing

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset

variable {P U A B : Finset ℕ} {u v m d q z g p : ℕ}

def innerKey (m g p q : ℕ) : Key :=
  if m/(g*p) = 3 ∨ m/(g*p) = 6 then ⟨g*q,p,q⟩ else ⟨g*p,q,p⟩

def outerKey (u v d q z : ℕ) : ℕ ⊕ Key :=
  if q = 2 then Sum.inl (outsideSite u v (d*q) z) else Sum.inr ⟨d,q,sideCode u z⟩

private theorem ratio (h : Base P u v m) (hd : d*q ∣ m) (hq : q.Prime) :
    d ∣ m ∧ 1 < m/d ∧ q ∣ m/d := by
  have hd' := (dvd_mul_right d q).trans hd
  have hd0 := Nat.pos_of_dvd_of_pos hd' h.pos
  obtain ⟨r,hr⟩ := hd
  have hdiv : q ∣ m/d := by
    rw [hr,mul_assoc,Nat.mul_div_cancel_left _ hd0]
    exact dvd_mul_right _ _
  have hpos := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hd') h.pos
  exact ⟨hd',hq.one_lt.trans_le (Nat.le_of_dvd hpos hdiv),hdiv⟩

theorem inner_mem (h : Base P u v m) (hU : A ⊆ U) (a : Inner A u v m g p q) :
    innerKey m g p q ∈ inside U u v m := by
  obtain ⟨hd,hb,hq⟩ := ratio h a.dvd a.pr
  have hp := a.pl.two_le
  have hlt := a.lt
  have hodd : 2 < q := by omega
  unfold innerKey
  split
  · rename_i hs
    have h3 : q = 3 := by
      have hl := Nat.le_of_dvd (show 0 < m/(g*p) by omega) hq
      have h6 : q ≤ 6 := by omega
      have hq6 : q ∣ 6 := by
        rcases hs with he|he
        · rw [he] at hq
          exact hq.trans (by decide : 3 ∣ 6)
        · rwa [he] at hq
      have hpr := a.pr
      interval_cases q <;> first | rfl | exact ((by decide : ¬Nat.Prime 6) hpr).elim | norm_num at hq6
    have h2 : p = 2 := by omega
    subst q
    subst p
    have hd' : g*3*2 ∣ m := by rw [show g*3*2=g*2*3 by ring]; exact a.dvd
    obtain ⟨hd3,hb3,_⟩ := ratio h hd' a.pl
    have hm := Nat.div_mul_cancel hd
    have hg := Nat.pos_of_dvd_of_pos hd h.pos
    have h24 : m/(g*3) = 2 ∨ m/(g*3) = 4 := by
      have hg3 : 0 < g*3 := by omega
      rcases hs with he|he
      · rw [he] at hm
        left
        rw [show m = 2*(g*3) by omega,Nat.mul_div_cancel _ hg3]
      · rw [he] at hm
        right
        rw [show m = 4*(g*3) by omega,Nat.mul_div_cancel _ hg3]
    refine mem_sigma.mpr ⟨(mem_layers h).mpr ⟨hd3,hb3,fun x hx hh => hU (a.right x hx hh)⟩,?_⟩
    simp only [labels,if_pos h24,mem_singleton]
  · rename_i hs
    have hn4 : p ≠ 4 := fun he => (by decide : ¬Nat.Prime 4) (he ▸ a.pl)
    exact mem_sigma.mpr ⟨(mem_layers h).mpr ⟨hd,hb,fun x hx hh => hU (a.left x hx hh)⟩,
      odd_label hb a.pr hodd hq hlt hn4 (fun e => (hs e).elim)⟩

theorem outer_mem (h : Base P u v m) (hU : A ⊆ U) (a : Outer A u v m d q z) :
    outerKey u v d q z ∈ supply U u v m := by
  unfold outerKey supply
  split
  · rw [inl_mem_disjSum]
    obtain ⟨hx,he⟩ := first_outside h a
    have hp := Nat.pos_of_dvd_of_pos a.ext.dvd h.pos
    exact mem_sdiff.mpr ⟨hU hx,fun h' => by have := mem_Icc.mp h'; omega⟩
  · rename_i hn
    rw [inr_mem_disjSum]
    obtain ⟨hd,hb,hq⟩ := ratio h a.ext.dvd a.prime
    have ho := a.prime.two_le
    have h2 : sideCode u z < 2 := by unfold sideCode; split <;> omega
    exact mem_sigma.mpr ⟨(mem_layers h).mpr ⟨hd,hb,fun x hx hh => hU (a.run x hx hh)⟩,
      odd_label hb a.prime (by omega) hq (by omega) (by omega) (fun _ => h2)⟩

theorem inner_injective {g' p' q' : ℕ} (h : Base P u v m)
    (ha : P ⊆ A) (hb : P ⊆ B) (hF : A ≠ B → NonemptyAP (A ∩ B))
    (a : Inner A u v m g p q) (b : Inner B u v m g' p' q')
    (he : innerKey m g p q = innerKey m g' p' q') : A = B := by
  have hp := a.pl.pos
  have hq := a.pr.pos
  have hl := a.lt
  have hl' := b.lt
  unfold innerKey at he
  split_ifs at he <;>
    have h1 := congrArg (fun k : Key => k.1) he <;>
    have h2 := congrArg (fun k : Key => k.2.1) he <;>
    have h3 := congrArg (fun k : Key => k.2.2) he <;>
    dsimp only at h1 h2 h3
  · subst p'
    subst q'
    have he' := (Nat.mul_left_inj hq.ne').mp h1
    subst g'
    exact inner_unique h ha hb hF a b
  · omega
  · omega
  · subst p'
    subst q'
    have he' := (Nat.mul_left_inj hp.ne').mp h1
    subst g'
    exact inner_unique h ha hb hF a b

theorem outer_injective {d' q' w : ℕ} (h : Base P u v m)
    (ha : P ⊆ A) (hb : P ⊆ B) (hF : A ≠ B → NonemptyAP (A ∩ B))
    (a : Outer A u v m d q z) (b : Outer B u v m d' q' w)
    (he : outerKey u v d q z = outerKey u v d' q' w) : A = B := by
  unfold outerKey at he
  split_ifs at he with hq hq' <;> try contradiction
  · subst q
    subst q'
    have he' := Sum.inl.inj he
    have h1 := (first_outside h a).2
    have h2 := (first_outside h b).2
    have hu := h.len
    have h3 := Nat.pos_of_dvd_of_pos a.ext.dvd h.pos
    have h4 := Nat.pos_of_dvd_of_pos b.ext.dvd h.pos
    have hd : d = d' := by omega
    subst d'
    exact outer_unique h ha hb hF a b (by omega)
  · have hk := Sum.inr.inj he
    have h1 : d = d' := congrArg Sigma.fst hk
    have h2 : q = q' := congrArg (fun k : Key => k.2.1) hk
    have h3 : sideCode u z = sideCode u w := congrArg (fun k : Key => k.2.2) hk
    subst d'
    subst q'
    apply outer_unique h ha hb hF a b
    unfold sideCode at h3
    split_ifs at h3 <;> omega

theorem separate {d' q' w : ℕ} (a : Inner A u v m g p q) :
    Sum.inr (innerKey m g p q) ≠ outerKey u v d' q' w := by
  have hp := a.pl.two_le
  have hq := a.pr.two_le
  have h2 : sideCode u w < 2 := by unfold sideCode; split <;> omega
  intro he
  unfold innerKey outerKey at he
  split_ifs at he <;> try contradiction
  all_goals
    have heq := congrArg (fun k : Key => k.2.2) (Sum.inr.inj he)
    dsimp only at heq
    omega

inductive Pays (A : Finset ℕ) (u v m : ℕ) : ℕ ⊕ Key → Prop where
  | inner {g p q} : Inner A u v m g p q → Pays A u v m (.inr (innerKey m g p q))
  | outer {d q z} : Outer A u v m d q z → Pays A u v m (outerKey u v d q z)

theorem unique_payment {i j : ℕ ⊕ Key} (h : Base P u v m)
    (ha : P ⊆ A) (hb : P ⊆ B) (hF : A ≠ B → NonemptyAP (A ∩ B))
    (a : Pays A u v m i) (b : Pays B u v m j) (he : i = j) : A = B := by
  cases a with
  | inner ai =>
    cases b with
    | inner bi => exact inner_injective h ha hb hF ai bi (Sum.inr.inj he)
    | outer _ => exact (separate ai he).elim
  | outer ao =>
    cases b with
    | inner bi => exact (separate bi he.symm).elim
    | outer bo => exact outer_injective h ha hb hF ao bo he

#print axioms unique_payment
end Erdos272.Nonstarred.Cutoff820.AllOrders
