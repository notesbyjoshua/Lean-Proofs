import Nonstarred.Cutoff820.AllOrders.Tracks
namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset

variable {P A B : Finset ℕ} {u v m d z : ℕ}

structure Outer (A : Finset ℕ) (u v m d q z : ℕ) : Prop where
  prime : q.Prime
  run : positiveRun A u v d
  ext : Track A u v m (d*q) z
  outside : z < u ∨ v < z
  least : ∀ e, Track A u v m e z → d*q ≤ e

structure Inner (A : Finset ℕ) (u v m g p q : ℕ) : Prop where
  pl : p.Prime
  pr : q.Prime
  lt : p < q
  dvd : g*p*q ∣ m
  left : positiveRun A u v (g*p)
  right : positiveRun A u v (g*q)
  miss : ¬positiveRun A u v g

theorem select (h : Base P u v m) (hs : Supported A u v m)
    (ha : P ⊆ A) (hn : ¬ NonemptyAP A) :
    (∃ g p q, Inner A u v m g p q) ∨ (∃ d q z, Outer A u v m d q z) := by
  classical
  let M := m.divisors.filter (positiveRun A u v)
  have hm {e} : e ∈ M ↔ e ∣ m ∧ positiveRun A u v e := by
    simp only [M,mem_filter,Nat.mem_divisors,h.pos.ne',ne_eq,not_false_eq_true,and_true]
  obtain ⟨e,he⟩ := hs u (ha h.ends.1)
  have hM : M.Nonempty := ⟨e,hm.mpr ⟨he.dvd,he.run⟩⟩
  let d := M.min' hM
  obtain ⟨hd,hr⟩ := hm.mp (min'_mem M hM)
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd h.pos
  by_cases hc : ∀ i ∈ M, d ∣ i
  · right
    have hex : ∃ z ∈ A, ¬ Track A u v m d z := by
      by_contra! hall
      exact hn (full_track_ap hd0 (by have := h.len; omega) (ha h.ends.1) hall)
    obtain ⟨z,hz,hbad⟩ := hex
    let T := m.divisors.filter (fun i => Track A u v m i z)
    have ht {i} : i ∈ T ↔ Track A u v m i z :=
      ⟨fun hi => (mem_filter.mp hi).2,fun hh => mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨hh.dvd,h.pos.ne'⟩,hh⟩⟩
    obtain ⟨i,hi⟩ := hs z hz
    have ht' : T.Nonempty := ⟨i,ht.mpr hi⟩
    let k := T.min' ht'
    have hk : Track A u v m k z := ht.mp (min'_mem T ht')
    have hdk := hc k (hm.mpr ⟨hk.dvd,hk.run⟩)
    have hout : z < u ∨ v < z := by
      by_contra! hz'
      apply hbad
      refine ⟨hd,hk.residue.of_dvd hdk,?_⟩
      intro x hl hu hx
      have hux : u ≤ x := by omega
      exact hr x (mem_Icc.mpr ⟨hux,by omega⟩) ((Nat.modEq_iff_dvd' hux).mp hx)
    obtain ⟨j,hj⟩ := hdk
    have hj1 : j ≠ 1 := by
      intro h1
      rw [h1,mul_one] at hj
      exact hbad (hj ▸ hk)
    obtain ⟨q,hq,r,heq⟩ := Nat.exists_prime_and_dvd hj1
    have hke : k = d*r*q := by rw [hj,heq]; ring
    refine ⟨d*r,q,z,hq,positiveRun_upward hr (dvd_mul_right _ _),hke ▸ hk,hout,?_⟩
    intro a htA
    rw [← hke]
    exact min'_le T a (ht.mpr htA)
  push_neg at hc
  obtain ⟨i,hi,hdi⟩ := hc
  obtain ⟨hid,hir⟩ := hm.mp hi
  have hmiss : ¬positiveRun A u v (d.gcd i) := by
    intro hg
    have hle := min'_le M _ (hm.mpr ⟨(Nat.gcd_dvd_left d i).trans hd,hg⟩)
    have heq : d.gcd i = d := le_antisymm (Nat.gcd_le_left i hd0) hle
    exact hdi (heq ▸ Nat.gcd_dvd_right d i)
  obtain ⟨g,p,q,_,hg,hp,hq,hne,hgp,hgq,hprod⟩ :=
    prime_obstruction_on_divisors h.pos.ne' (positiveRun A u v)
      (fun h1 h2 _ => positiveRun_upward h1 h2) hr hir hd hid hmiss
  left
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · exact ⟨g,p,q,hp,hq,hlt,hprod,hgp,hgq,hg⟩
  · exact ⟨g,q,p,hq,hp,hlt,by rwa [show g*q*p=g*p*q by ring],hgq,hgp,hg⟩

theorem next_site (h : Base P u v m) (hd : d ∣ m) (hr : positiveRun A u v d) :
    u+d ∈ A := by
  have := Nat.le_of_dvd h.pos hd
  have := h.len
  exact hr _ (mem_Icc.mpr ⟨by omega,by omega⟩) (by simp)

theorem inner_unique {g p q : ℕ} (h : Base P u v m) (ha : P ⊆ A) (hb : P ⊆ B)
    (hF : A ≠ B → NonemptyAP (A ∩ B)) (a : Inner A u v m g p q)
    (b : Inner B u v m g p q) : A = B := by
  by_contra hne
  obtain ⟨e,ht,he⟩ := common_track h ha hb (hF hne) (ha h.ends.1) (hb h.ends.1)
  have hd := (dvd_mul_right (g*p) q).trans a.dvd
  have hd' : g*q ∣ m := (dvd_mul_right (g*q) p).trans (by rw [show g*q*p=g*p*q by ring]; exact a.dvd)
  have hg := Nat.dvd_gcd (he _ (next_site h hd a.left) (next_site h hd b.left))
    (he _ (next_site h hd' a.right) (next_site h hd' b.right))
  rw [Nat.gcd_mul_left,((Nat.coprime_primes a.pl a.pr).mpr a.lt.ne).gcd_eq_one,mul_one] at hg
  exact a.miss (positiveRun_upward ht.run hg)

theorem outer_unique {q w : ℕ} (h : Base P u v m) (ha : P ⊆ A) (hb : P ⊆ B)
    (hF : A ≠ B → NonemptyAP (A ∩ B)) (a : Outer A u v m d q z)
    (b : Outer B u v m d q w) (side : z < u ↔ w < u) : A = B := by
  have key {C D : Finset ℕ} {x y : ℕ} (hc : P ⊆ C) (hd : P ⊆ D)
      (hc' : Outer C u v m d q x) (hd' : Outer D u v m d q y)
      (hl : min u y ≤ x) (hr : x ≤ max v y) (hap : NonemptyAP (C ∩ D)) : False := by
    have hdm := (dvd_mul_right d q).trans hc'.ext.dvd
    have hcx := hc'.ext.fill x (min_le_right _ _) (le_max_right _ _) hc'.ext.residue
    have hdx := hd'.ext.fill x hl hr hc'.ext.residue
    obtain ⟨e,ht,he⟩ := common_track h hc hd hap hcx hdx
    have hed := he d (next_site h hdm hc'.run) (next_site h hdm hd'.run)
    have hd0 := Nat.pos_of_dvd_of_pos hdm h.pos
    have h1 := Nat.le_of_dvd hd0 hed
    have h2 := hc'.least e ht
    have h3 := Nat.mul_le_mul_left d hc'.prime.two_le
    omega
  by_contra hne
  have huv := h.len
  have hz := a.outside
  have hw := b.outside
  by_cases hle : min u w ≤ z ∧ z ≤ max v w
  · exact key ha hb a b hle.1 hle.2 (hF hne)
  · exact key hb ha b a (by omega) (by omega) (by rw [inter_comm]; exact hF hne)

def sideCode (u z : ℕ) := if z < u then 0 else 1

def outsideSite (u v e z : ℕ) := if z < u then u-e else v+e

theorem first_outside {q : ℕ} (h : Base P u v m) (a : Outer A u v m d q z) :
    let x := outsideSite u v (d*q) z
    x ∈ A ∧ (z < u ∧ u = x+d*q ∨ v < z ∧ x = v+d*q) := by
  have hu := h.len
  have he := a.ext.dvd.trans h.step
  have hp := Nat.pos_of_dvd_of_pos a.ext.dvd h.pos
  rcases a.outside with hz|hz
  · have hdiv := (Nat.modEq_iff_dvd' hz.le).mp a.ext.residue.symm
    have hle := Nat.le_of_dvd (show 0 < u-z by omega) hdiv
    simp only [outsideSite,if_pos hz]
    refine ⟨a.ext.fill _ (by omega) (by omega) ?_,Or.inl ⟨hz,by omega⟩⟩
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (Nat.sub_le _ _)).mpr
    rw [show u-(u-d*q) = d*q by omega]
  · have huv : u ≤ v := by omega
    have hm := (Nat.modEq_iff_dvd' huv).mpr he
    have hdiv := (Nat.modEq_iff_dvd' hz.le).mp (hm.symm.trans a.ext.residue)
    have hle := Nat.le_of_dvd (show 0 < z-v by omega) hdiv
    simp only [outsideSite,if_neg (by omega : ¬z < u)]
    exact ⟨a.ext.fill _ (by omega) (by omega) (hm.trans (by simp [Nat.ModEq])),Or.inr ⟨hz,trivial⟩⟩

#print axioms select
#print axioms outer_unique
end Erdos272.Nonstarred.Cutoff820.AllOrders
