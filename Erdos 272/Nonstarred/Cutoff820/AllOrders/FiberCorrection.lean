import Nonstarred.Cutoff820.AllOrders.BridgeSpan

/-! Full prime powers. Work with steps realized by a single row. A run
in the union of the rows alone would not give the intersection needed
to rule out a charge to the removed ticket. -/
namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

def fullFactor (m b : ℕ) : Prop :=
  ¬ b.minFac ∣ m/b ∧ (b.primeFactors.erase b.minFac).Nonempty

noncomputable def refinedCorrection (N j m : ℕ) :=
  ∑ b ∈ (Icc 2 m).filter (fun b => b ∣ m),
    ((j*(m.primeFactors.filter fun p => p < b.minFac).card +
      ∑ p ∈ b.primeFactors.erase m.minFac, min (2*j) ((N-m)*(b/p)/m)) -
      (b.totient + if fullFactor m b then j else 0))

namespace Bridge
variable {n u v m d e p z j N : ℕ} {P A B U V : Finset ℕ} {F S : Finset (Finset ℕ)}

noncomputable def realized (S : Finset (Finset ℕ)) (U : Finset ℕ) (u v m : ℕ) :=
  (layers (reserve S U u v m) u v m).filter fun d => ∃ B ∈ S, positiveRun B u v d

noncomputable def active (S : Finset (Finset ℕ)) (U : Finset ℕ) (u v m : ℕ) :=
  (realized S U u v m).sigma fun d => tags m (m/d)

theorem active_claim (h : Base P u v m) (hb : ∀ B ∈ S, B ⊆ U) (ha : A ∈ S)
    {k : Ticket} (hc : Claim u v m A k) : k ∈ active S U u v m := by
  obtain ⟨hl,ht⟩ := mem_sigma.mp (claim_mem h hb ha hc)
  refine mem_sigma.mpr ⟨mem_filter.mpr ⟨hl,A,ha,?_⟩,ht⟩
  cases hc with
  | hole a => exact a.2.2.1
  | side a => exact a.run

/-- A ticket on the prime chain above d. -/
def Removed (d : ℕ) (k : Ticket) : Prop :=
  ∃ p a : ℕ, p.Prime ∧ ¬ p ∣ d ∧ k = ⟨d*p^a,.inl p⟩

private theorem strip {g a : ℕ} (hp : p.Prime) (hd : ¬ p ∣ d) (h : d ∣ g*p^a) : d ∣ g :=
  (((hp.coprime_iff_not_dvd.mpr hd).symm).pow_right a).dvd_of_dvd_mul_right h

theorem removed_injective {k : Ticket} (hd : Removed d k) (he : Removed e k) : d = e := by
  obtain ⟨p,i,hp,hd,rfl⟩ := hd
  obtain ⟨q,a,hq,he,eq⟩ := he
  have heq : p = q := Sum.inl.inj (congrArg (fun t : Ticket => t.2) eq)
  subst q
  have hf : d*p^i = e*p^a := congrArg Sigma.fst eq
  exact Nat.dvd_antisymm (strip hp hd (hf ▸ dvd_mul_right d (p^i) : d ∣ e*p^a))
    (strip hp he (hf.symm ▸ dvd_mul_right e (p^a) : e ∣ d*p^i))

theorem removed_cost {k : Ticket} (h : Removed d k) : cost n u v j k = j := by
  obtain ⟨p,a,_,_,rfl⟩ := h
  rfl

theorem removed_exists (h : Base P u v m) (hb : ∀ B ∈ S, B ⊆ U)
    (hd : d ∈ realized S U u v m) (he : fullFactor m (m/d)) :
    ∃ k ∈ active S U u v m, Removed d k := by
  obtain ⟨hl,A,ha,hr⟩ := mem_filter.mp hd
  obtain ⟨hdiv,hgt,_⟩ := (mem_layers h).mp hl
  let p := (m/d).minFac
  have hp := Nat.minFac_prime hgt.ne'
  have hpd : p ∣ m/d := Nat.minFac_dvd _
  obtain ⟨hnd,q,hq⟩ := he
  rw [Nat.div_div_self hdiv h.pos.ne'] at hnd
  obtain ⟨hne,hq⟩ := mem_erase.mp hq
  obtain ⟨hqp,hqd,_⟩ := Nat.mem_primeFactors.mp hq
  obtain ⟨i,b,hnb,hb'⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show m/d ≠ 0 by omega) p hp.ne_one
  have hb1 : 1 < b := by
    have hb0 : b ≠ 0 := by intro h₀; rw [h₀,mul_zero] at hb'; omega
    by_contra! hle
    rw [show b=1 by omega,mul_one] at hb'
    exact hne (Nat.prime_eq_prime_of_dvd_pow hqp hp (hb' ▸ hqd : q ∣ p^i))
  have hd' : b ∣ m/d := ⟨p^i,by rw [hb',mul_comm]⟩
  have lt : p < b.minFac := by
    have hle : p ≤ b.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime hb1.ne').two_le
      ((Nat.minFac_dvd b).trans hd')
    exact lt_of_le_of_ne hle (fun h' => hnb (h'.symm ▸ Nat.minFac_dvd b))
  have hval : m = b*(d*p^i) := by
    calc
      m = d*(m/d) := (Nat.mul_div_cancel' hdiv).symm
      _ = _ := by rw [hb']; ring
  have hdv : d*p^i ∣ m := ⟨b,by rw [hval,mul_comm]⟩
  have hq' := Nat.div_eq_of_eq_mul_left (Nat.pos_of_dvd_of_pos hdv h.pos) hval
  have hh := positiveRun_upward hr (dvd_mul_right d (p^i))
  have hL : d*p^i ∈ realized S U u v m := mem_filter.mpr ⟨(mem_layers h).mpr
    ⟨hdv,by rwa [hq'],reserve_run hb ha hdv hh⟩,A,ha,hh⟩
  refine ⟨⟨d*p^i,.inl p⟩,mem_sigma.mpr ⟨hL,?_⟩,p,i,hp,hnd,rfl⟩
  apply inl_mem_disjSum.mpr
  exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨hp,hpd.trans (Nat.div_dvd_of_dvd hdiv),h.pos.ne'⟩,by rwa [hq']⟩

theorem hole_blocked {g r s : ℕ} (h : Base P u v m) (ha : P ⊆ A) (hb : P ⊆ B)
    (hf : A ≠ B → NonemptyAP (A ∩ B)) (a : Inner A u v m g r s)
    (hc : positiveRun B u v g) : False := by
  by_cases heq : A = B
  · subst B
    exact a.miss hc
  obtain ⟨e,ht,he⟩ := common_track h ha hb (hf heq) (ha h.ends.1) (hb h.ends.1)
  have hd := (dvd_mul_right (g*r) s).trans a.dvd
  have hd' : g*s ∣ m := (dvd_mul_right (g*s) r).trans (by rw [show g*s*r=g*r*s by ring]; exact a.dvd)
  have hr := positiveRun_upward hc (dvd_mul_right g r)
  have hs := positiveRun_upward hc (dvd_mul_right g s)
  have hg := Nat.dvd_gcd (he _ (next_site h hd a.left) (next_site h hd hr))
    (he _ (next_site h hd' a.right) (next_site h hd' hs))
  rw [Nat.gcd_mul_left,((Nat.coprime_primes a.pl a.pr).mpr a.lt.ne).gcd_eq_one,mul_one] at hg
  exact a.miss (positiveRun_upward ht.run hg)

theorem removed_free {k : Ticket} (h : Base P u v m) (hF : Admissible n F) (hs : S ⊆ F)
    (hp : ∀ A ∈ S, P ⊆ A) (ha : A ∈ S) (hd : d ∈ realized S U u v m)
    (he : Removed d k) (hc : Claim u v m A k) : False := by
  obtain ⟨_,B,hb,hr⟩ := mem_filter.mp hd
  obtain ⟨p,i,hp',hnd,rfl⟩ := he
  cases hc with
  | hole a =>
    obtain ⟨_,_,_,_,_,_,g,l,hg,⟨r,s,hi⟩,_⟩ := a
    have hdg := strip hp' hnd (hg ▸ dvd_mul_right d (p^i) : d ∣ g*p^l)
    exact hole_blocked h (hp _ ha) (hp _ hb) (hF.1.1.2 _ (hs ha) _ (hs hb)) hi
      (positiveRun_upward hr hdg)

private theorem both_costs {α β : Type} (s : Finset α) (t : Finset β) (f : α ⊕ β → ℕ) :
    ∑ a ∈ s.disjSum t, f a = (∑ a ∈ s, f (.inl a)) + ∑ a ∈ t, f (.inr a) := by
  induction s using Finset.induction_on with
  | empty => simp [empty_disjSum]
  | @insert a s ha ih =>
    have he : (insert a s).disjSum t = insert (.inl a) (s.disjSum t) := by
      ext x
      cases x <;> simp
    rw [he,sum_insert (by simp [ha]),sum_insert ha,ih,add_assoc]

private theorem finite_pair_cost (hu : 1 ≤ u) (hv : v ≤ n) (hm : v = u+m) (hm0 : 0 < m)
    (hn : n-1 ≤ N) (hd : d ∣ m) (hp : p ∣ m/d) :
    min j ((u-1)/(d*p)) + min j ((n-v)/(d*p)) ≤ min (2*j) ((N-m)*(m/d/p)/m) := by
  apply le_min (by omega)
  have he := (Nat.dvd_div_iff_mul_dvd hd).mp hp
  have h1 := Nat.div_mul_le_self (u-1) (d*p)
  have h2 := Nat.div_mul_le_self (n-v) (d*p)
  let t := min j ((u-1)/(d*p)) + min j ((n-v)/(d*p))
  have ht : t*(d*p) ≤ N-m := by
    have h := Nat.mul_le_mul_right (d*p)
      (show t ≤ (u-1)/(d*p)+(n-v)/(d*p) by unfold t; omega)
    rw [Nat.add_mul ((u-1)/(d*p)) ((n-v)/(d*p))] at h
    omega
  apply (Nat.le_div_iff_mul_le hm0).mpr
  rw [Nat.div_div_eq_div_mul]
  have h := Nat.mul_le_mul_right (m/(d*p)) ht
  rw [mul_assoc,Nat.mul_div_cancel' he] at h
  exact h

theorem active_budget (h : Base P u v m) (hu : 1 ≤ u) (hv : v ≤ n)
    (hm : v = u+m) (hn : n-1 ≤ N) (S : Finset (Finset ℕ)) (U : Finset ℕ) (j : ℕ) :
    ∑ k ∈ active S U u v m, cost n u v j k ≤
      (reserve S U u v m \ P).card +
      (∑ d ∈ realized S U u v m, if fullFactor m (m/d) then j else 0) +
      refinedCorrection N j m := by
  let V := reserve S U u v m
  let L := realized S U u v m
  have hL : L ⊆ layers V u v m := filter_subset _ _
  let f := fun b : ℕ => j*(m.primeFactors.filter fun p => p < b.minFac).card +
    ∑ p ∈ b.primeFactors.erase m.minFac, min (2*j) ((N-m)*(b/p)/m)
  have inj : Set.InjOn (fun d => m/d) (↑L : Set ℕ) := by
    intro x hx y hy he
    have h1 := Nat.div_div_self ((mem_layers h).mp (hL (show x ∈ L from hx))).1 h.pos.ne'
    have h2 := Nat.div_div_self ((mem_layers h).mp (hL (show y ∈ L from hy))).1 h.pos.ne'
    change m/x = m/y at he
    rw [he,h2] at h1
    exact h1.symm
  have sub : L.image (fun d => m/d) ⊆ (Icc 2 m).filter (fun b => b ∣ m) := by
    intro b hb
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hb
    obtain ⟨hd,hb,_⟩ := (mem_layers h).mp (hL hd)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hb,Nat.div_le_self _ _⟩,Nat.div_dvd_of_dvd hd⟩
  have hc := sum_le_sum_of_subset (f := fun b => f b - (b.totient + if fullFactor m b then j else 0)) sub
  rw [sum_image inj] at hc
  have hl : ∑ d ∈ L, (m/d).totient ≤ (V \ P).card :=
    (sum_le_sum_of_subset hL).trans ((layer_capacity h).trans
      (card_le_card (sdiff_subset_sdiff inter_subset_left (Subset.refl _))))
  refine le_trans ?_ (Nat.add_le_add (Nat.add_le_add_right hl _) hc)
  rw [active,sum_sigma,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro d hd
  have hd' := ((mem_layers h).mp (hL hd)).1
  refine le_trans (b := f (m/d)) ?_ (by omega)
  rw [tags,both_costs,sum_product]
  unfold f
  apply Nat.add_le_add
  · simp [cost,mul_comm]
  · apply sum_le_sum
    intro p hp
    have hp' := (Nat.mem_primeFactors.mp (mem_erase.mp hp).2).2.1
    simpa [sum_range_succ,cost,room] using
      (finite_pair_cost (j := j) hu hv hm h.pos hn hd' hp')


theorem billed_budget (h : Base P u v m) (hF : Admissible n F) (hs : S ⊆ F)
    (hp : ∀ A ∈ S, P ⊆ A) (hb : ∀ A ∈ S, A ⊆ U)
    (hu : 1 ≤ u) (hv : v ≤ n) (hm : v = u+m) (hn : n-1 ≤ N) (j : ℕ)
    (T : Finset Ticket) (hc : ∀ k ∈ T, ∃ A ∈ S, Claim u v m A k) :
    ∑ k ∈ T, cost n u v j k ≤ (reserve S U u v m \ P).card + refinedCorrection N j m := by
  let D := (realized S U u v m).filter fun d => fullFactor m (m/d)
  have ex (d : ℕ) : ∃ k, d ∈ D → k ∈ active S U u v m ∧ Removed d k := by
    by_cases hd : d ∈ D
    · obtain ⟨k,hm',hr⟩ := removed_exists h hb (mem_filter.mp hd).1 (mem_filter.mp hd).2
      exact ⟨k,fun _ => ⟨hm',hr⟩⟩
    exact ⟨⟨0,.inl 0⟩,fun e => (hd e).elim⟩
  choose f hf using ex
  have hinj : Set.InjOn f (↑D : Set ℕ) := by
    intro d hd e he heq
    have hh := (hf d hd).2
    rw [heq] at hh
    exact removed_injective hh (hf e he).2
  have hdis : Disjoint T (D.image f) := by
    apply disjoint_left.mpr
    intro k hk hk'
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hk'
    obtain ⟨A,ha,hc'⟩ := hc _ hk
    exact removed_free h hF hs hp ha (mem_filter.mp hd).1 (hf d hd).2 hc'
  have sub : T ∪ D.image f ⊆ active S U u v m := by
    intro k hk
    rcases mem_union.mp hk with h₁|h₂
    · obtain ⟨A,ha,hc'⟩ := hc _ h₁
      exact active_claim h hb ha hc'
    obtain ⟨d,hd,rfl⟩ := mem_image.mp h₂
    exact (hf d hd).1
  have ht := (sum_le_sum_of_subset (f := cost n u v j) sub).trans
    (active_budget h hu hv hm hn S U j)
  rw [sum_union hdis,sum_image hinj] at ht
  have heq : (∑ d ∈ D, cost n u v j (f d)) =
      ∑ d ∈ realized S U u v m, if fullFactor m (m/d) then j else 0 := by
    rw [← sum_filter]
    exact sum_congr rfl fun d hd => removed_cost (hf d hd).2
  rw [heq] at ht
  omega

theorem refined_progression (h : Base P u v m) (hF : Admissible n F) (hs : S ⊆ F)
    (hp : ∀ A ∈ S, P ⊆ A) (hb : ∀ A ∈ S, A ⊆ U)
    (hm : v = u+m) (hn : n-1 ≤ N) (j : ℕ) :
    ∑ A ∈ S, min j (deficit A) ≤ (U \ P).card + refinedCorrection N j m := by
  rcases S.eq_empty_or_nonempty with he|⟨A,ha⟩
  · simp [he]
  let V := reserve S U u v m
  let T := tickets V u v m
  let R := fun B => T.filter (Claim u v m B)
  have hsub : P ⊆ V := by
    have hr : positiveRun A u v m := by
      intro x hx hd
      obtain ⟨hl,hh⟩ := mem_Icc.mp hx
      exact hp A ha ((h.mem x).mpr ⟨hl,hh,(Nat.modEq_iff_dvd' hl).mpr hd⟩)
    intro x hx
    obtain ⟨hl,hh,hx'⟩ := (h.mem x).mp hx
    exact reserve_run hb ha (dvd_refl m) hr x (mem_Icc.mpr ⟨hl,hh⟩)
      ((Nat.modEq_iff_dvd' hl).mp hx')
  have hrow (B) (b : B ∈ S) := span_row h (hp B b) hm
    (fun _ hx => mem_Icc.mpr (hF.1.1.1 B (hs b) _ hx)) (R B)
    (fun _ hc => mem_filter.mpr ⟨claim_mem h hb b hc,hc⟩) j
  have ht := sum_le_sum hrow
  rw [sum_add_distrib] at ht
  have dis : Set.PairwiseDisjoint (↑S : Set (Finset ℕ)) R := by
    intro B b C c hne
    exact disjoint_left.mpr (fun _ hi hk => hne (claim_unique h (hp B b) (hp C c)
      (hF.1.1.2 B (hs b) C (hs c)) (mem_filter.mp hi).2 (mem_filter.mp hk).2 rfl))
  rw [← sum_biUnion dis] at ht
  have hrt : ∀ k ∈ S.biUnion R, ∃ A ∈ S, Claim u v m A k := by
    intro k hk
    obtain ⟨B,b,hB⟩ := mem_biUnion.mp hk
    exact ⟨B,b,(mem_filter.mp hB).2⟩
  have hu := (hF.1.1.1 A (hs ha) _ (hp A ha h.ends.1)).1
  have hv := (hF.1.1.1 A (hs ha) _ (hp A ha h.ends.2.2)).2
  have h₁ := billed_budget h hF hs hp hb hu hv hm hn j _ hrt
  change (∑ k ∈ S.biUnion R, cost n u v j k) ≤ (V \ P).card + refinedCorrection N j m at h₁
  have h₂ := loose_count h hF hs hp hb
  have h₃ : V ⊆ U := filter_subset _ _
  have h₄ := card_sdiff_add_card_eq_card h₃
  have h₅ := card_sdiff_add_card_eq_card hsub
  have h₆ := card_sdiff_add_card_eq_card (hsub.trans h₃)
  change (∑ B ∈ S, (loose u v m B).card) ≤ (U \ V).card at h₂
  omega

end Bridge

variable {n N u v : ℕ} {F S : Finset (Finset ℕ)} {U : Finset ℕ}

theorem refined_ordered (hF : Admissible n F) (hs : S ⊆ F) (huv : u < v)
    (hp : ∀ A ∈ S, u ∈ A ∧ v ∈ A) (hb : ∀ A ∈ S, A ⊆ U) (hn : n-1 ≤ N) (j : ℕ) :
    ∑ A ∈ S, min j (deficit A) ≤ U.card - 2 + refinedCorrection N j (v-u) := by
  rcases S.eq_empty_or_nonempty with he|⟨A,ha⟩
  · simp [he]
  have hsub (B) (h : B ∈ S) : ({u,v} : Finset ℕ) ⊆ B := by
    simp [insert_subset_iff,(hp B h).1,(hp B h).2]
  have h := Bridge.refined_progression (bridge_base huv) hF hs hsub hb (by omega) hn j
  rwa [card_sdiff ((hsub A ha).trans (hb A ha)),card_pair huv.ne] at h

theorem refined_pairs (hF : Admissible n F) (hn : n-1 ≤ N) (j : ℕ) :
    PairPrice F (fun A => min j (deficit A)) (refinedCorrection N j) := by
  intro S x y U hs hne hp hb
  have hf : S ⊆ F := hs.trans (filter_subset _ _)
  rcases lt_or_gt_of_ne hne with h|h
  · rw [contactGap,Nat.sub_eq_zero_of_le h.le,zero_add]
    exact refined_ordered hF hf h hp hb hn j
  · rw [contactGap,Nat.sub_eq_zero_of_le h.le,add_zero]
    exact refined_ordered hF hf h (fun A ha => (hp A ha).symm) hb hn j

end Erdos272.Nonstarred.Cutoff820.AllOrders

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

noncomputable def wideCorrection (j m : ℕ) :=
  ∑ b ∈ (Icc 2 m).filter (fun b => b ∣ m),
    ((j*(m.primeFactors.filter fun p => p < b.minFac).card +
      2*j*(b.primeFactors.erase m.minFac).card) -
      (b.totient + if fullFactor m b then j else 0))

theorem correction_le_wide (N j m : ℕ) : refinedCorrection N j m ≤ wideCorrection j m := by
  apply sum_le_sum
  intro b _
  apply Nat.sub_le_sub_right
  apply Nat.add_le_add_left
  have h := sum_le_sum (s := b.primeFactors.erase m.minFac)
    (fun p _ => min_le_left (2*j) ((N-m)*(b/p)/m))
  rwa [sum_const,smul_eq_mul,mul_comm _ (2*j)] at h

noncomputable def fiberCorrection (N j : ℕ) : ℕ → ℕ :=
  if N ≤ 840 then refinedCorrection 839 j
  else if N ≤ 999 then refinedCorrection 998 j
  else if N ≤ 1499 then refinedCorrection 1498 j
  else wideCorrection j

theorem fiber_pairs {n N : ℕ} {F : Finset (Finset ℕ)} (hF : Admissible n F)
    (hN : n ≤ N) (j : ℕ) :
    PairPrice F (fun A => min j (deficit A)) (fiberCorrection N j) := by
  unfold fiberCorrection
  split
  · exact refined_pairs hF (by omega) j
  split
  · exact refined_pairs hF (by omega) j
  split
  · exact refined_pairs hF (by omega) j
  intro S x y U hs hne hp hb
  exact (refined_pairs hF (N := n-1) le_rfl j hs hne hp hb).trans
    (Nat.add_le_add_left (correction_le_wide _ _ _) _)

end Erdos272.Nonstarred.Cutoff820.AllOrders
