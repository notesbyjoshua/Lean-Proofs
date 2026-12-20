import Nonstarred.Cutoff820.AllOrders.BridgeKeys
import Nonstarred.Cutoff820.AllOrders.ClippedPairs

/-! Clipped fixed-pair bounds. Internal missing grids and exterior
extensions have separate labels. Rows receiving neither kind pay for
their deletions from pairwise disjoint sets of unreserved sites. -/

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Bridge
open Finset
open scoped Classical
variable {u v m d e p z : ℕ} {P A B : Finset ℕ}

/-- A principal row has a complete run whose step divides every other
complete step between the anchors. -/
structure MainRun (A : Finset ℕ) (u v m d : ℕ) : Prop where
  dvd : d ∣ m
  run : positiveRun A u v d
  divides : ∀ i, i ∣ m → positiveRun A u v i → d ∣ i

def Complete (A : Finset ℕ) (u v m : ℕ) := ∃ d, MainRun A u v m d

theorem run_or_inner (h : Base P u v m) (ha : P ⊆ A)
    (hn : ¬ Complete A u v m) : ∃ g p q, Inner A u v m g p q := by
  let M := m.divisors.filter (positiveRun A u v)
  have hm {e} : e ∈ M ↔ e ∣ m ∧ positiveRun A u v e := by
    simp only [M,mem_filter,Nat.mem_divisors,h.pos.ne',ne_eq,not_false_eq_true,and_true]
  have hM : M.Nonempty := by
    refine ⟨m,hm.mpr ⟨dvd_refl _,?_⟩⟩
    intro x hx hd
    obtain ⟨hl,hr⟩ := mem_Icc.mp hx
    exact ha ((h.mem x).mpr ⟨hl,hr,(Nat.modEq_iff_dvd' hl).mpr hd⟩)
  let d := M.min' hM
  obtain ⟨hd,hr⟩ := hm.mp (min'_mem M hM)
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd h.pos
  have hc : ¬ ∀ i ∈ M, d ∣ i := fun hh =>
    hn ⟨d,hd,hr,fun i hi hi' => hh i (hm.mpr ⟨hi,hi'⟩)⟩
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
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · exact ⟨g,p,q,hp,hq,hlt,hprod,hgp,hgq,hg⟩
  · exact ⟨g,q,p,hq,hp,hlt,by rwa [show g*q*p=g*p*q by ring],hgq,hgp,hg⟩

/-- A missing step g with every proper multiple present. The label retains
the step d obtained by stripping the whole least prime power from m/g. -/
def Hole (A : Finset ℕ) (u v m d p : ℕ) :=
  d ∣ m ∧ 1 < m/d ∧ positiveRun A u v d ∧ p.Prime ∧ p ∣ m ∧ p < (m/d).minFac ∧
    ∃ g a, d = g*p^a ∧ (∃ r s, Inner A u v m g r s) ∧
      ∀ k, g ∣ k → k ∣ m → g < k → positiveRun A u v k

private theorem lift_factor {g k q : ℕ} (hg : g ∣ k) (hk : k ∣ m) (hp : q.Prime)
    (hd : g*q ∣ m) (hn : ¬ g*q ∣ k) (hm : 0 < m) : q ∣ m/k := by
  obtain ⟨a,ha⟩ := hg
  have h₁ : m = g*(a*(m/k)) := by rw [← mul_assoc,← ha,Nat.mul_div_cancel' hk]
  have h₂ := (Nat.mul_dvd_mul_iff_left (Nat.pos_of_dvd_of_pos (show g ∣ m from
    (dvd_mul_right g q).trans hd) hm)).mp (show g*q ∣ g*(a*(m/k)) by rwa [← h₁])
  exact (hp.dvd_mul.mp h₂).resolve_left fun h => hn (by rw [ha]; exact Nat.mul_dvd_mul_left g h)

set_option maxHeartbeats 800000 in
theorem hole_exists (h : Base P u v m) (ha : P ⊆ A) (hn : ¬ Complete A u v m) :
    ∃ d p, Hole A u v m d p := by
  obtain ⟨g,r,s,a⟩ := run_or_inner h ha hn
  let M := m.divisors.filter fun k => g ∣ k ∧ ¬positiveRun A u v k
  have hgr := (dvd_mul_right (g*r) s).trans a.dvd
  have hgs : g*s ∣ m := (dvd_mul_right (g*s) r).trans
    (by rw [show g*s*r=g*r*s by ring]; exact a.dvd)
  have hg := (dvd_mul_right g r).trans hgr
  have hM : M.Nonempty :=
    ⟨g,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hg,h.pos.ne'⟩,dvd_refl _,a.miss⟩⟩
  let k := M.max' hM
  have hkm : k ∈ M := max'_mem M hM
  obtain ⟨hk,hgk,hmiss⟩ := mem_filter.mp hkm
  have hkd := (Nat.mem_divisors.mp hk).1
  have hk0 := Nat.pos_of_dvd_of_pos hkd h.pos
  have hmax (l) (hd : k ∣ l) (hl : l ∣ m) (ht : k < l) : positiveRun A u v l := by
    by_contra he
    exact (not_le_of_gt ht) (le_max' M l (mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hl,h.pos.ne'⟩,hgk.trans hd,he⟩))
  have hr := lift_factor hgk hkd a.pl hgr (fun e => hmiss (positiveRun_upward a.left e)) h.pos
  have hs := lift_factor hgk hkd a.pr hgs (fun e => hmiss (positiveRun_upward a.right e)) h.pos
  have hr' : k*r ∣ m := (Nat.dvd_div_iff_mul_dvd hkd).mp hr
  have hs' : k*s ∣ m := (Nat.dvd_div_iff_mul_dvd hkd).mp hs
  have hprod : k*r*s ∣ m := by
    have hh := ((Nat.coprime_primes a.pl a.pr).mpr a.lt.ne).mul_dvd_of_dvd_of_dvd hr hs
    rw [mul_assoc]
    exact (Nat.dvd_div_iff_mul_dvd hkd).mp hh
  have hinner : Inner A u v m k r s :=
    ⟨a.pl,a.pr,a.lt,hprod,
      hmax _ (dvd_mul_right _ _) hr' (by simpa using Nat.mul_lt_mul_of_pos_left a.pl.one_lt hk0),
      hmax _ (dvd_mul_right _ _) hs' (by simpa using Nat.mul_lt_mul_of_pos_left a.pr.one_lt hk0),hmiss⟩
  have hmk := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hkd) h.pos
  have hgt := a.pl.one_lt.trans_le (Nat.le_of_dvd hmk hr)
  let p := (m/k).minFac
  have hp := Nat.minFac_prime hgt.ne'
  have hpd : p ∣ m/k := Nat.minFac_dvd _
  obtain ⟨i,b,hnb,hb⟩ := Nat.exists_eq_pow_mul_and_not_dvd hmk.ne' p hp.ne_one
  have hi : i ≠ 0 := by
    intro he
    rw [he,pow_zero,one_mul] at hb
    exact hnb (hb ▸ hpd)
  have hb1 : 1 < b := by
    have hb0 : b ≠ 0 := by intro he; rw [he,mul_zero] at hb; omega
    by_contra! hle
    rw [show b=1 by omega,mul_one] at hb
    have h₁ := Nat.prime_eq_prime_of_dvd_pow a.pl hp (hb ▸ hr : r ∣ p^i)
    have h₂ := Nat.prime_eq_prime_of_dvd_pow a.pr hp (hb ▸ hs : s ∣ p^i)
    exact a.lt.ne (h₁.trans h₂.symm)
  have hb' : b ∣ m/k := ⟨p^i,by rw [hb,mul_comm]⟩
  have hl : p < b.minFac := by
    have hle : p ≤ b.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime hb1.ne').two_le
      ((Nat.minFac_dvd b).trans hb')
    exact lt_of_le_of_ne hle (fun he => hnb (he.symm ▸ Nat.minFac_dvd b))
  have hval : m = b*(k*p^i) := by
    calc
      m = k*(m/k) := (Nat.mul_div_cancel' hkd).symm
      _ = _ := by rw [hb]; ring
  have hd : k*p^i ∣ m := ⟨b,by rw [hval,mul_comm]⟩
  have ht : k < k*p^i := by
    simpa using Nat.mul_lt_mul_of_pos_left (one_lt_pow₀ hp.one_lt hi) hk0
  refine ⟨k*p^i,p,hd,?_,hmax _ (dvd_mul_right _ _) hd ht,hp,
    hpd.trans (Nat.div_dvd_of_dvd hkd),?_,k,i,rfl,⟨r,s,hinner⟩,hmax⟩
  · rwa [Nat.div_eq_of_eq_mul_left (by omega : 0 < k*p^i) hval]
  · rwa [Nat.div_eq_of_eq_mul_left (by omega : 0 < k*p^i) hval]

private theorem hole_conflict {g r s : ℕ} (h : Base P u v m)
    (ha : P ⊆ A) (hb : P ⊆ B) (hf : NonemptyAP (A ∩ B)) (a : Inner A u v m g r s)
    (hc : ∀ k, g ∣ k → k ∣ m → g < k → positiveRun B u v k) : False := by
  obtain ⟨e,ht,he⟩ := common_track h ha hb hf (ha h.ends.1) (hb h.ends.1)
  have hd := (dvd_mul_right (g*r) s).trans a.dvd
  have hd' : g*s ∣ m := (dvd_mul_right (g*s) r).trans (by rw [show g*s*r=g*r*s by ring]; exact a.dvd)
  have hg0 := Nat.pos_of_dvd_of_pos ((dvd_mul_right g r).trans hd) h.pos
  have hr := hc _ (dvd_mul_right _ _) hd (by simpa using Nat.mul_lt_mul_of_pos_left a.pl.one_lt hg0)
  have hs := hc _ (dvd_mul_right _ _) hd' (by simpa using Nat.mul_lt_mul_of_pos_left a.pr.one_lt hg0)
  have hg := Nat.dvd_gcd (he _ (next_site h hd a.left) (next_site h hd hr))
    (he _ (next_site h hd' a.right) (next_site h hd' hs))
  rw [Nat.gcd_mul_left,((Nat.coprime_primes a.pl a.pr).mpr a.lt.ne).gcd_eq_one,mul_one] at hg
  exact a.miss (positiveRun_upward ht.run hg)

theorem hole_unique (h : Base P u v m) (ha : P ⊆ A) (hb : P ⊆ B)
    (hf : A ≠ B → NonemptyAP (A ∩ B)) (a : Hole A u v m d p) (b : Hole B u v m d p) :
    A = B := by
  by_contra hne
  obtain ⟨_,_,_,hp,_,_,g,i,he,⟨r,s,hi⟩,hc⟩ := a
  obtain ⟨_,_,_,_,_,_,k,l,hk,⟨t,w,hl⟩,hc'⟩ := b
  have cmp : g ∣ k ∨ k ∣ g := by
    rcases le_total i l with hle|hle
    · right
      apply (Nat.mul_dvd_mul_iff_right (Nat.pow_pos hp.pos : 0 < p^i)).mp
      rw [← he,hk]
      exact Nat.mul_dvd_mul_left _ (pow_dvd_pow _ hle)
    · left
      apply (Nat.mul_dvd_mul_iff_right (Nat.pow_pos hp.pos : 0 < p^l)).mp
      rw [← hk,he]
      exact Nat.mul_dvd_mul_left _ (pow_dvd_pow _ hle)
  rcases cmp with hg|hg
  · refine hole_conflict h hb ha (by rw [inter_comm]; exact hf hne) hl ?_
    intro x hx hd' hlt
    have hle := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (hx.trans hd') h.pos) hg
    exact hc x (hg.trans hx) hd' (hle.trans_lt hlt)
  · refine hole_conflict h ha hb (hf hne) hi ?_
    intro x hx hd' hlt
    have hle := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (hx.trans hd') h.pos) hg
    exact hc' x (hg.trans hx) hd' (hle.trans_lt hlt)

#print axioms hole_exists
#print axioms hole_unique
end Erdos272.Nonstarred.Cutoff820.AllOrders.Bridge

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Bridge
open Finset
open scoped Classical

variable {u v m d e p z i : ℕ} {P A B : Finset ℕ}

/-- A site outside the principal run can be left uncharged to a layer
only if every extension step has acquired the least prime of the gap. -/
def Clear (A : Finset ℕ) (u v m d : ℕ) :=
  ∀ z ∈ A, ¬Track A u v m d z → ∀ e, Track A u v m e z → d*m.minFac ∣ e

structure Side (A : Finset ℕ) (u v m e p z : ℕ) : Prop where
  prime : p.Prime
  other : p ≠ m.minFac
  run : positiveRun A u v e
  ext : Track A u v m (e*p) z
  outside : z < u ∨ v < z
  minimal : ∀ k, Track A u v m k z → k ∣ e → False

theorem side_at {t : ℕ} (h : Base P u v m) (a : MainRun A u v m d)
    (hn : ¬Track A u v m d z) (ht : Track A u v m t z) (ht' : ¬d*m.minFac ∣ t) :
    ∃ e p, Side A u v m e p z := by
  let T := m.divisors.filter fun k => Track A u v m k z ∧ ¬d*m.minFac ∣ k
  have hm {k} : k ∈ T ↔ Track A u v m k z ∧ ¬d*m.minFac ∣ k :=
    ⟨fun hk => (mem_filter.mp hk).2,fun hk => mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hk.1.dvd,h.pos.ne'⟩,hk⟩⟩
  have hT : T.Nonempty := ⟨t,hm.mpr ⟨ht,ht'⟩⟩
  let k := T.min' hT
  have hkT : k ∈ T := min'_mem T hT
  obtain ⟨hk,hk'⟩ := hm.mp hkT
  have hdk := a.divides _ hk.dvd hk.run
  have hout : z < u ∨ v < z := by
    by_contra! he
    apply hn
    refine ⟨a.dvd,hk.residue.of_dvd hdk,?_⟩
    intro x hl hu hx
    have hux : u ≤ x := by omega
    exact a.run x (mem_Icc.mpr ⟨hux,by omega⟩) ((Nat.modEq_iff_dvd' hux).mp hx)
  obtain ⟨j,hj⟩ := hdk
  have hj1 : j ≠ 1 := by
    intro h1
    rw [h1,mul_one] at hj
    exact hn (hj ▸ hk)
  obtain ⟨p,hp,r,heq⟩ := Nat.exists_prime_and_dvd hj1
  have hke : k = d*r*p := by rw [hj,heq]; ring
  have hne : p ≠ m.minFac := by
    intro hc
    apply hk'
    rw [← hc,hke,show d*r*p = d*p*r by ring]
    exact dvd_mul_right _ _
  refine ⟨d*r,p,hp,hne,positiveRun_upward a.run (dvd_mul_right _ _),hke ▸ hk,hout,?_⟩
  intro l hl hd
  have h₀ : d*r ∣ k := by rw [hke]; exact dvd_mul_right _ _
  have hpos := Nat.pos_of_dvd_of_pos (h₀.trans hk.dvd) h.pos
  have he : l ∈ T := hm.mpr ⟨hl,fun h' => hk' (h'.trans (hd.trans h₀))⟩
  have hle : k ≤ l := min'_le T _ he
  have hlt : d*r < k := by rw [hke]; simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt hpos
  exact (not_le_of_gt hlt) (hle.trans (Nat.le_of_dvd hpos hd))

theorem side_exists (h : Base P u v m) (a : MainRun A u v m d)
    (hn : ¬ Clear A u v m d) : ∃ e p z, Side A u v m e p z := by
  unfold Clear at hn
  push_neg at hn
  obtain ⟨z,hz,hn,t,ht,ht'⟩ := hn
  obtain ⟨e,p,b⟩ := side_at h a hn ht ht'
  exact ⟨e,p,z,b⟩

theorem side_unique {w : ℕ} (h : Base P u v m) (ha : P ⊆ A) (hb : P ⊆ B)
    (hf : A ≠ B → NonemptyAP (A ∩ B)) (a : Side A u v m e p z)
    (b : Side B u v m e p w) (hs : sideCode u z = sideCode u w) : A = B := by
  have key {C D : Finset ℕ} {x y : ℕ} (hc : P ⊆ C) (hd : P ⊆ D)
      (hc' : Side C u v m e p x) (hd' : Side D u v m e p y)
      (hl : min u y ≤ x) (hr : x ≤ max v y) (hap : NonemptyAP (C ∩ D)) : False := by
    have hem := (dvd_mul_right e p).trans hc'.ext.dvd
    have hcx := hc'.ext.fill x (min_le_right _ _) (le_max_right _ _) hc'.ext.residue
    have hdx := hd'.ext.fill x hl hr hc'.ext.residue
    obtain ⟨k,ht,he⟩ := common_track h hc hd hap hcx hdx
    exact hc'.minimal k ht (he e (next_site h hem hc'.run) (next_site h hem hd'.run))
  by_contra hne
  have huv := h.len
  have hz := a.outside
  have hw := b.outside
  have he : z < u ↔ w < u := by unfold sideCode at hs; split_ifs at hs <;> omega
  by_cases hle : min u w ≤ z ∧ z ≤ max v w
  · exact key ha hb a b hle.1 hle.2 (hf hne)
  · exact key hb ha b a (by omega) (by omega) (by rw [inter_comm]; exact hf hne)

private theorem extra_divides (h : Base P u v m) (ha : P ⊆ A) (hb : P ⊆ B)
    (hf : NonemptyAP (A ∩ B)) (a : MainRun A u v m d) (b : MainRun B u v m e)
    (ac : ∀ k, Track A u v m k z → d*m.minFac ∣ k) (hz : z ∈ A) (hz' : z ∈ B) (ht : ¬Track A u v m d z) :
    1 < m ∧ d*m.minFac ∣ d.lcm e := by
  obtain ⟨k,hk,he⟩ := common_track h ha hb hf hz hz'
  have hk0 := Nat.pos_of_dvd_of_pos hk.dvd h.pos
  have hd0 := Nat.pos_of_dvd_of_pos a.dvd h.pos
  have hne : k ≠ d := by intro hh; exact ht (hh ▸ hk)
  have hgt : 1 < m := by
    have := Nat.le_of_dvd h.pos hk.dvd
    have := Nat.le_of_dvd h.pos a.dvd
    omega
  have hm := Nat.lcm_dvd a.dvd b.dvd
  exact ⟨hgt,(ac k hk).trans (he _
    (next_site h hm (positiveRun_upward a.run (Nat.dvd_lcm_left _ _)))
    (next_site h hm (positiveRun_upward b.run (Nat.dvd_lcm_right _ _))))⟩

/-- Two uncharged off-run sites cannot coincide. Both dπ and eπ
would divide lcm(d,e), forcing lcm(d,e)π to divide lcm(d,e). -/
theorem clear_unique (h : Base P u v m) (ha : P ⊆ A) (hb : P ⊆ B)
    (hf : A ≠ B → NonemptyAP (A ∩ B)) (a : MainRun A u v m d) (b : MainRun B u v m e)
    (ac : ∀ k, Track A u v m k z → d*m.minFac ∣ k) (bc : ∀ k, Track B u v m k z → e*m.minFac ∣ k)
    (hz : z ∈ A) (hz' : z ∈ B) (ht : ¬Track A u v m d z) (ht' : ¬Track B u v m e z) : A = B := by
  by_contra hne
  obtain ⟨hm,h₁⟩ := extra_divides h ha hb (hf hne) a b ac hz hz' ht
  have h₂ := (extra_divides h hb ha (by rw [inter_comm]; exact hf hne) b a bc hz' hz ht').2
  rw [Nat.lcm_comm e d] at h₂
  have hh := Nat.lcm_dvd h₁ h₂
  rw [Nat.lcm_mul_right] at hh
  have hl := Nat.pos_of_dvd_of_pos (Nat.lcm_dvd a.dvd b.dvd) h.pos
  have hlt : d.lcm e < d.lcm e * m.minFac := by
    simpa using Nat.mul_lt_mul_of_pos_left (Nat.minFac_prime hm.ne').one_lt hl
  exact (not_le_of_gt hlt) (Nat.le_of_dvd hl hh)

#print axioms side_exists
#print axioms side_unique
#print axioms clear_unique
end Erdos272.Nonstarred.Cutoff820.AllOrders.Bridge

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical
namespace Bridge

variable {u v m d e p z n : ℕ} {P A B U : Finset ℕ} {F S : Finset (Finset ℕ)}

noncomputable def reserve (S : Finset (Finset ℕ)) (U : Finset ℕ) (u v m : ℕ) :=
  U.filter fun z => z ∈ Icc u v ∧ ∃ B ∈ S, ∃ e, Track B u v m e z

theorem reserve_run (hb : ∀ B ∈ S, B ⊆ U) (ha : A ∈ S)
    (hd : d ∣ m) (hr : positiveRun A u v d) :
    positiveRun (reserve S U u v m) u v d := by
  intro x hx he
  obtain ⟨hl,hh⟩ := mem_Icc.mp hx
  refine mem_filter.mpr ⟨hb A ha (hr x hx he),hx,A,ha,d,hd,(Nat.modEq_iff_dvd' hl).mpr he,?_⟩
  intro y hy hy' hm
  have huy : u ≤ y := by omega
  exact hr _ (mem_Icc.mpr ⟨huy,by omega⟩) ((Nat.modEq_iff_dvd' huy).mp hm)

private theorem internal (a : MainRun A u v m d) (hz : z ∈ Icc u v)
    (ht : Track A u v m e z) : Track A u v m d z := by
  obtain ⟨hl,hh⟩ := mem_Icc.mp hz
  refine ⟨a.dvd,ht.residue.of_dvd (a.divides _ ht.dvd ht.run),?_⟩
  intro x hx hx' hm
  have hux : u ≤ x := by omega
  exact a.run _ (mem_Icc.mpr ⟨hux,by omega⟩) ((Nat.modEq_iff_dvd' hux).mp hm)

/-- Sites outside the principal run. -/
noncomputable def extra (u v m : ℕ) (A : Finset ℕ) :=
  A.filter fun z => ∀ d, MainRun A u v m d → ¬Track A u v m d z

theorem extra_cost (h : Base P u v m) (ha : P ⊆ A) (a : MainRun A u v m d) :
    deficit A ≤ (extra u v m A).card := by
  let R := A.filter (Track A u v m d)
  have hpos := Nat.pos_of_dvd_of_pos a.dvd h.pos
  have huv : u ≤ v := by have := h.len; omega
  have hu : u ∈ R := by
    refine mem_filter.mpr ⟨ha h.ends.1,a.dvd,Nat.ModEq.refl _,?_⟩
    intro x hx hx' hm
    have hux : u ≤ x := by omega
    exact a.run _ (mem_Icc.mpr ⟨hux,by omega⟩) ((Nat.modEq_iff_dvd' hux).mp hm)
  have hap : NonemptyAP R := by
    refine full_track_ap (m := m) hpos huv hu ?_
    intro z hz
    have ht := (mem_filter.mp hz).2
    refine ⟨a.dvd,ht.residue,?_⟩
    intro x hl hh hm
    exact mem_filter.mpr ⟨ht.fill x hl hh hm,a.dvd,hm,
      fun y hy hy' hmy => ht.fill y (by omega) (by omega) hmy⟩
  have hl : R.card ≤ longest A :=
    le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),hap⟩)
  refine (Nat.sub_le_sub_left hl A.card).trans ((le_card_sdiff R A).trans (card_le_card ?_))
  intro z hz
  obtain ⟨hz,ho⟩ := mem_sdiff.mp hz
  refine mem_filter.mpr ⟨hz,?_⟩
  intro k hk ht
  have he := Nat.dvd_antisymm (hk.divides _ a.dvd a.run) (a.divides _ hk.dvd hk.run)
  exact ho (mem_filter.mpr ⟨hz,he ▸ ht⟩)

theorem extra_free (h : Base P u v m) (hF : Admissible n F) (hs : S ⊆ F)
    (hp : ∀ A ∈ S, P ⊆ A) (hb : ∀ A ∈ S, A ⊆ U) (ha : A ∈ S)
    (a : MainRun A u v m d) : extra u v m A ⊆ U \ reserve S U u v m := by
  intro z hz
  obtain ⟨hz,ht⟩ := mem_filter.mp hz
  refine mem_sdiff.mpr ⟨hb A ha hz,?_⟩
  intro h'
  obtain ⟨_,hi,B,hb',e,he⟩ := mem_filter.mp h'
  apply ht d a
  by_cases heq : B = A
  · subst B
    exact internal a hi he
  have hz' := he.fill _ (min_le_right _ _) (le_max_right _ _) he.residue
  obtain ⟨k,hk,_⟩ := common_track h (hp A ha) (hp B hb')
    (hF.1.1.2 A (hs ha) B (hs hb') (Ne.symm heq)) hz hz'
  exact internal a hi hk

inductive Claim (u v m : ℕ) (A : Finset ℕ) : Ticket → Prop
| hole {d p : ℕ} : Hole A u v m d p → Claim u v m A ⟨d,.inl p⟩
| side {e p z : ℕ} : Side A u v m e p z → Claim u v m A ⟨e,.inr (p,sideCode u z)⟩

theorem claim_mem (h : Base P u v m) (hb : ∀ B ∈ S, B ⊆ U) (ha : A ∈ S)
    {k : Ticket} (hc : Claim u v m A k) : k ∈ tickets (reserve S U u v m) u v m := by
  cases hc with
  | hole a =>
    obtain ⟨hd,hl,hr,hp,hpm,hlt,_⟩ := a
    exact mem_sigma.mpr ⟨(mem_layers h).mpr ⟨hd,hl,reserve_run hb ha hd hr⟩,
      inl_mem_disjSum.mpr (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hpm,h.pos.ne'⟩,hlt⟩)⟩
  | @side e p z a =>
    have he := (dvd_mul_right _ _).trans a.ext.dvd
    have hpm := (Nat.dvd_div_iff_mul_dvd he).mpr a.ext.dvd
    have hb0 := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd he) h.pos
    have hl := a.prime.one_lt.trans_le (Nat.le_of_dvd hb0 hpm)
    exact mem_sigma.mpr ⟨(mem_layers h).mpr ⟨he,hl,reserve_run hb ha he a.run⟩,
      inr_mem_disjSum.mpr (mem_product.mpr ⟨mem_erase.mpr ⟨a.other,
        Nat.mem_primeFactors.mpr ⟨a.prime,hpm,hb0.ne'⟩⟩,mem_range.mpr
          (by unfold sideCode; split <;> omega)⟩)⟩

theorem claim_unique (h : Base P u v m) (ha : P ⊆ A) (hb : P ⊆ B)
    (hf : A ≠ B → NonemptyAP (A ∩ B)) {i k : Ticket} (a : Claim u v m A i)
    (b : Claim u v m B k) (he : i = k) : A = B := by
  have h₁ := congrArg (fun t : Ticket => t.1) he
  have h₂ := congrArg (fun t : Ticket => t.2) he
  cases a with
  | @hole d p ai =>
    cases b with
    | @hole e q bi =>
      change d = e at h₁
      have h₃ : p = q := Sum.inl.inj h₂
      subst e
      subst q
      exact hole_unique h ha hb hf ai bi
    | side _ => contradiction
  | @side d p z ai =>
    cases b with
    | hole _ => contradiction
    | @side e q w bi =>
      change d = e at h₁
      have h₃ : (p,sideCode u z) = (q,sideCode u w) := Sum.inr.inj h₂
      obtain ⟨hp,hs⟩ := Prod.mk.inj h₃
      subst e
      subst q
      exact side_unique h ha hb hf ai bi hs

private theorem uncharged (h : Base P u v m) (ha : P ⊆ A)
    (hn : ¬ ∃ k, Claim u v m A k) : ∃ d, MainRun A u v m d ∧ Clear A u v m d := by
  have hc : Complete A u v m := by
    by_contra he
    obtain ⟨d,p,a⟩ := hole_exists h ha he
    exact hn ⟨_,.hole a⟩
  obtain ⟨d,a⟩ := hc
  refine ⟨d,a,?_⟩
  by_contra he
  obtain ⟨e,p,z,b⟩ := side_exists h a he
  exact hn ⟨_,.side b⟩

/-- The argument applies to a full marked progression as well as a pair.
The board U is an arbitrary finite set in the original coordinates. -/
theorem progression (h : Base P u v m) (hF : Admissible n F) (hs : S ⊆ F)
    (hp : ∀ A ∈ S, P ⊆ A) (hb : ∀ A ∈ S, A ⊆ U) (j : ℕ) :
    ∑ A ∈ S, min j (deficit A) ≤ (U \ P).card + bridgeCorrection j m := by
  rcases S.eq_empty_or_nonempty with he|⟨A,ha⟩
  · simp [he]
  have hsub : P ⊆ reserve S U u v m := by
    have hr : positiveRun A u v m := by
      intro x hx hd
      obtain ⟨hl,hh⟩ := mem_Icc.mp hx
      exact hp A ha ((h.mem x).mpr ⟨hl,hh,(Nat.modEq_iff_dvd' hl).mpr hd⟩)
    intro x hx
    obtain ⟨hl,hh,hm⟩ := (h.mem x).mp hx
    exact reserve_run hb ha (dvd_refl m) hr x (mem_Icc.mpr ⟨hl,hh⟩)
      ((Nat.modEq_iff_dvd' hl).mp hm)
  refine combine h (filter_subset _ _) hsub _ (fun _ _ => min_le_left _ _)
    (Claim u v m) (extra u v m) (fun _ a _ c => claim_mem h hb a c) ?_ ?_ ?_
  · intro B b C c k hb' hc'
    exact claim_unique h (hp B b) (hp C c) (hF.1.1.2 B (hs b) C (hs c)) hb' hc' rfl
  · intro B b hno
    obtain ⟨d,a,_⟩ := uncharged h (hp B b) hno
    exact ⟨extra_free h hF hs hp hb b a,(min_le_right _ _).trans (extra_cost h (hp B b) a)⟩
  · intro B b C c hno hno' z hz hz'
    obtain ⟨d,a,ac⟩ := uncharged h (hp B b) hno
    obtain ⟨e,f,fc⟩ := uncharged h (hp C c) hno'
    obtain ⟨hz,ht⟩ := mem_filter.mp hz
    obtain ⟨hz',ht'⟩ := mem_filter.mp hz'
    exact clear_unique h (hp B b) (hp C c) (hF.1.1.2 B (hs b) C (hs c)) a f (ac z hz (ht d a)) (fc z hz' (ht' e f))
      hz hz' (ht d a) (ht' e f)

end Bridge

variable {n j u v : ℕ} {F S : Finset (Finset ℕ)} {U : Finset ℕ}

theorem bridge_base (huv : u < v) : Base {u,v} u v (v-u) := by
  refine ⟨by omega,dvd_refl _,by omega,?_⟩
  intro x
  simp only [mem_insert,mem_singleton]
  constructor
  · rintro (rfl|rfl)
    · exact ⟨le_rfl,huv.le,Nat.ModEq.refl _⟩
    exact ⟨huv.le,le_rfl,(Nat.modEq_iff_dvd' huv.le).mpr (dvd_refl _)⟩
  · rintro ⟨hl,hr,hm⟩
    rcases eq_or_lt_of_le hl with h|h
    · exact Or.inl h.symm
    have := Nat.le_of_dvd (show 0 < x-u by omega) ((Nat.modEq_iff_dvd' hl).mp hm)
    omega

theorem bridge_ordered (hF : Admissible n F) (hs : S ⊆ F) (huv : u < v)
    (hp : ∀ A ∈ S, u ∈ A ∧ v ∈ A) (hb : ∀ A ∈ S, A ⊆ U) (j : ℕ) :
    ∑ A ∈ S, min j (deficit A) ≤ U.card - 2 + bridgeCorrection j (v-u) := by
  rcases S.eq_empty_or_nonempty with he|⟨A,ha⟩
  · simp [he]
  have hsub (B) (h : B ∈ S) : ({u,v} : Finset ℕ) ⊆ B := by
    simp [insert_subset_iff,(hp B h).1,(hp B h).2]
  have h := Bridge.progression (bridge_base huv) hF hs hsub hb j
  rwa [card_sdiff ((hsub A ha).trans (hb A ha)),card_pair huv.ne] at h

theorem bridge_all (hF : Admissible n F) (j : ℕ) :
    PairPrice F (fun A => min j (deficit A)) (bridgeCorrection j) := by
  intro S x y U hs hne hp hb
  have hf : S ⊆ F := hs.trans (filter_subset _ _)
  rcases lt_or_gt_of_ne hne with h|h
  · rw [contactGap,Nat.sub_eq_zero_of_le h.le,zero_add]
    exact bridge_ordered hF hf h hp hb j
  · rw [contactGap,Nat.sub_eq_zero_of_le h.le,add_zero]
    exact bridge_ordered hF hf h (fun A ha => (hp A ha).symm) hb j

theorem bridge_pairs (_hn : 820 ≤ n) (hF : Admissible n F) (_hl : 2 ≤ j) (_hu : j ≤ 5) :
    PairPrice F (fun A => min j (deficit A)) (bridgeCorrection j) :=
  bridge_all hF j

#print axioms Bridge.progression
#print axioms bridge_ordered
#print axioms bridge_all
#print axioms bridge_pairs
end Erdos272.Nonstarred.Cutoff820.AllOrders
