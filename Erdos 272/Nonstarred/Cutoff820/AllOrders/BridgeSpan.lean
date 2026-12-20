import Nonstarred.Cutoff820.AllOrders.BridgePairs

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

/-- The multiplier N is an upper bound on the original board span.
The quotient is taken only after the multiplication. -/
def spanCorrection (N j m : ℕ) :=
  ∑ b ∈ (Icc 2 m).filter (fun b => b ∣ m),
    ((j*(m.primeFactors.filter fun p => p < b.minFac).card +
      ∑ p ∈ b.primeFactors.erase m.minFac, min (2*j) ((N-m)*(b/p)/m)) - b.totient)

namespace Bridge
variable {n u v m d e p z j N : ℕ} {P A B U V : Finset ℕ} {F S : Finset (Finset ℕ)}

def room (n u v side : ℕ) := if side = 0 then u-1 else n-v

def cost (n u v j : ℕ) (k : Ticket) :=
  Sum.elim (fun _ => j) (fun t : ℕ × ℕ => min j (room n u v t.2 / (k.1*t.1))) k.2

private theorem sum_both {α β : Type} (s : Finset α) (t : Finset β) (f : α ⊕ β → ℕ) :
    ∑ a ∈ s.disjSum t, f a = (∑ a ∈ s, f (.inl a)) + ∑ a ∈ t, f (.inr a) := by
  induction s using Finset.induction_on with
  | empty => simp [empty_disjSum]
  | @insert a s ha ih =>
    have he : (insert a s).disjSum t = insert (.inl a) (s.disjSum t) := by
      ext x
      cases x <;> simp
    rw [he,sum_insert (by simp [ha]),sum_insert ha,ih,add_assoc]

private theorem cost_pair (hu : 1 ≤ u) (hv : v ≤ n) (hm : v = u+m) (hm0 : 0 < m)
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

theorem span_budget (h : Base P u v m) (hu : 1 ≤ u) (hv : v ≤ n)
    (hm : v = u+m) (hn : n-1 ≤ N) (V : Finset ℕ) (j : ℕ) :
    ∑ k ∈ tickets V u v m, cost n u v j k ≤ (V \ P).card + spanCorrection N j m := by
  let L := layers V u v m
  let f := fun b : ℕ => j*(m.primeFactors.filter fun p => p < b.minFac).card +
    ∑ p ∈ b.primeFactors.erase m.minFac, min (2*j) ((N-m)*(b/p)/m)
  have inj : Set.InjOn (fun d => m/d) (↑L : Set ℕ) := by
    intro x hx y hy he
    have h1 := Nat.div_div_self ((mem_layers h).mp (show x ∈ L from hx)).1 h.pos.ne'
    have h2 := Nat.div_div_self ((mem_layers h).mp (show y ∈ L from hy)).1 h.pos.ne'
    change m/x = m/y at he
    rw [he,h2] at h1
    exact h1.symm
  have sub : L.image (fun d => m/d) ⊆ (Icc 2 m).filter (fun b => b ∣ m) := by
    intro b hb
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hb
    obtain ⟨hd,hb,_⟩ := (mem_layers h).mp hd
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hb,Nat.div_le_self _ _⟩,Nat.div_dvd_of_dvd hd⟩
  have hc := sum_le_sum_of_subset (f := fun b => f b - b.totient) sub
  rw [sum_image inj] at hc
  have hl : ∑ d ∈ L, (m/d).totient ≤ (V \ P).card :=
    (layer_capacity h).trans (card_le_card (sdiff_subset_sdiff inter_subset_left (Subset.refl _)))
  refine le_trans ?_ (Nat.add_le_add hl hc)
  rw [tickets,sum_sigma,← sum_add_distrib]
  apply sum_le_sum
  intro d hd
  have hd' := ((mem_layers h).mp hd).1
  refine le_trans (b := f (m/d)) ?_ (by omega)
  rw [tags,sum_both,sum_product]
  unfold f
  apply Nat.add_le_add
  · simp [cost,mul_comm]
  · apply sum_le_sum
    intro p hp
    have hp' := (Nat.mem_primeFactors.mp (mem_erase.mp hp).2).2.1
    simpa [sum_range_succ,cost,room] using
      (cost_pair (j := j) hu hv hm h.pos hn hd' hp')

/-- A side has at most one owner, but may have fewer than j sites. -/
def slots (n u v : ℕ) (k : Ticket) : Finset ℕ :=
  Sum.elim (fun _ => ∅) (fun t : ℕ × ℕ =>
    let step := k.1*t.1
    (range (room n u v t.2 / step)).image fun i =>
      if t.2 = 0 then u-(i+1)*step else v+(i+1)*step) k.2

private theorem slots_le (k : Ticket) (hk : cost n u v j k < j) :
    (slots n u v k).card ≤ cost n u v j k := by
  rcases k with ⟨d,p|⟨p,t⟩⟩
  · exact (lt_irrefl j hk).elim
  · change min j (room n u v t/(d*p)) < j at hk
    change ((range (room n u v t/(d*p))).image _).card ≤ min j (room n u v t/(d*p))
    exact (card_image_le.trans_eq (card_range _)).trans (by omega)

theorem side_slot (hm : v = u+m) (hpos : 0 < m) (hz : z ∈ Icc 1 n)
    (a : Side A u v m d p z) : z ∈ slots n u v ⟨d,.inr (p,sideCode u z)⟩ := by
  have hd := Nat.pos_of_dvd_of_pos a.ext.dvd hpos
  obtain ⟨hl,hr⟩ := mem_Icc.mp hz
  rcases a.outside with h|h
  · have hdv := (Nat.modEq_iff_dvd' h.le).mp a.ext.residue.symm
    obtain ⟨i,hi⟩ := hdv
    have hn : i ≠ 0 := by intro he; rw [he,mul_zero] at hi; omega
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [mul_comm] at hi
    have hi₁ : (i+1)*(d*p) = i.succ*(d*p) := rfl
    simp only [slots,Sum.elim_inr,sideCode,if_pos h,room,if_true]
    exact mem_image.mpr ⟨i,mem_range.mpr ((Nat.le_div_iff_mul_le hd).mpr (by omega)),by rw [hi₁]; omega⟩
  · have huv : u ≤ v := by omega
    have he : u ≡ v [MOD d*p] :=
      (Nat.modEq_iff_dvd' huv).mpr (by rw [hm,Nat.add_sub_cancel_left]; exact a.ext.dvd)
    obtain ⟨i,hi⟩ := (Nat.modEq_iff_dvd' h.le).mp (he.symm.trans a.ext.residue)
    have hn : i ≠ 0 := by intro he'; rw [he',mul_zero] at hi; omega
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [mul_comm] at hi
    have hi₁ : (i+1)*(d*p) = i.succ*(d*p) := rfl
    simp only [slots,Sum.elim_inr,sideCode,if_neg (show ¬z < u by omega),room,
      if_neg (by decide : (1:ℕ) ≠ 0)]
    exact mem_image.mpr ⟨i,mem_range.mpr ((Nat.le_div_iff_mul_le hd).mpr (by omega)),by rw [hi₁]; omega⟩

noncomputable def loose (u v m : ℕ) (A : Finset ℕ) :=
  (extra u v m A).filter fun z => Complete A u v m ∧ ¬∃ d p, Side A u v m d p z

private theorem loose_info (h : Base P u v m) (hz : z ∈ loose u v m A) :
    ∃ d, MainRun A u v m d ∧ z ∈ A ∧ ¬Track A u v m d z ∧
      ∀ k, Track A u v m k z → d*m.minFac ∣ k := by
  obtain ⟨hx,⟨d,a⟩,hn⟩ := mem_filter.mp hz
  obtain ⟨hz,he⟩ := mem_filter.mp hx
  refine ⟨d,a,hz,he d a,?_⟩
  intro k hk
  by_contra ht
  exact hn (side_at h a (he d a) hk ht)

theorem loose_count (h : Base P u v m) (hF : Admissible n F) (hs : S ⊆ F)
    (hp : ∀ A ∈ S, P ⊆ A) (hb : ∀ A ∈ S, A ⊆ U) :
    ∑ A ∈ S, (loose u v m A).card ≤ (U \ reserve S U u v m).card := by
  rw [← card_sigma]
  apply card_le_card_of_injOn (fun t : Σ _ : Finset ℕ, ℕ => t.2)
  · rintro ⟨A,z⟩ ht
    obtain ⟨ha,hz⟩ := mem_sigma.mp ht
    obtain ⟨d,a,_⟩ := loose_info h hz
    exact extra_free h hF hs hp hb ha a (mem_filter.mp hz).1
  · rintro ⟨A,z⟩ ha ⟨B,y⟩ hb' he
    change z = y at he
    subst y
    obtain ⟨ha,hz⟩ := mem_sigma.mp ha
    obtain ⟨hb',hy⟩ := mem_sigma.mp hb'
    obtain ⟨d,a,hz,ht,ac⟩ := loose_info h hz
    obtain ⟨e,b,hy,ht',bc⟩ := loose_info h hy
    have he := clear_unique h (hp A ha) (hp B hb') (hF.1.1.2 A (hs ha) B (hs hb'))
      a b ac bc hz hy ht ht'
    subst B
    rfl

theorem span_row (h : Base P u v m) (ha : P ⊆ A) (hm : v = u+m)
    (hb : A ⊆ Icc 1 n) (T : Finset Ticket) (hc : ∀ k, Claim u v m A k → k ∈ T) (j : ℕ) :
    min j (deficit A) ≤ (loose u v m A).card + ∑ k ∈ T, cost n u v j k := by
  by_cases hh : j ≤ ∑ k ∈ T, cost n u v j k
  · omega
  have ht (k) (hk : k ∈ T) : cost n u v j k < j :=
    lt_of_le_of_lt (single_le_sum (f := cost n u v j) (fun _ _ => Nat.zero_le _) hk)
      (lt_of_not_ge hh)
  have hmain : Complete A u v m := by
    by_contra he
    obtain ⟨d,p,a⟩ := hole_exists h ha he
    exact (lt_irrefl j) (ht _ (hc _ (.hole a)))
  obtain ⟨d,a⟩ := hmain
  have sub : extra u v m A ⊆ loose u v m A ∪ T.biUnion (slots n u v) := by
    intro z hz
    by_cases he : ∃ e p, Side A u v m e p z
    · obtain ⟨e,p,b⟩ := he
      exact mem_union_right _ (mem_biUnion.mpr ⟨_,hc _ (.side b),
        side_slot hm h.pos (hb (mem_filter.mp hz).1) b⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hz,⟨d,a⟩,he⟩)
  refine (min_le_right _ _).trans ((extra_cost h ha a).trans
    ((card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))))
  exact card_biUnion_le.trans (sum_le_sum (fun k hk => slots_le k (ht k hk)))

theorem span_progression (h : Base P u v m) (hF : Admissible n F) (hs : S ⊆ F)
    (hp : ∀ A ∈ S, P ⊆ A) (hb : ∀ A ∈ S, A ⊆ U)
    (hm : v = u+m) (hn : n-1 ≤ N) (j : ℕ) :
    ∑ A ∈ S, min j (deficit A) ≤ (U \ P).card + spanCorrection N j m := by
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
  have hrt : S.biUnion R ⊆ T := by
    intro k hk
    obtain ⟨B,_,hB⟩ := mem_biUnion.mp hk
    exact (mem_filter.mp hB).1
  have hu := (hF.1.1.1 A (hs ha) _ (hp A ha h.ends.1)).1
  have hv := (hF.1.1.1 A (hs ha) _ (hp A ha h.ends.2.2)).2
  have h₁ := (sum_le_sum_of_subset (f := cost n u v j) hrt).trans (span_budget h hu hv hm hn V j)
  have h₂ := loose_count h hF hs hp hb
  have h₃ : V ⊆ U := filter_subset _ _
  have h₄ := card_sdiff_add_card_eq_card h₃
  have h₅ := card_sdiff_add_card_eq_card hsub
  have h₆ := card_sdiff_add_card_eq_card (hsub.trans h₃)
  change (∑ B ∈ S, (loose u v m B).card) ≤ (U \ V).card at h₂
  omega

end Bridge

variable {n N u v : ℕ} {F S : Finset (Finset ℕ)} {U : Finset ℕ}

theorem span_ordered (hF : Admissible n F) (hs : S ⊆ F) (huv : u < v)
    (hp : ∀ A ∈ S, u ∈ A ∧ v ∈ A) (hb : ∀ A ∈ S, A ⊆ U) (hn : n-1 ≤ N) (j : ℕ) :
    ∑ A ∈ S, min j (deficit A) ≤ U.card - 2 + spanCorrection N j (v-u) := by
  rcases S.eq_empty_or_nonempty with he|⟨A,ha⟩
  · simp [he]
  have hsub (B) (h : B ∈ S) : ({u,v} : Finset ℕ) ⊆ B := by
    simp [insert_subset_iff,(hp B h).1,(hp B h).2]
  have h := Bridge.span_progression (bridge_base huv) hF hs hsub hb (by omega) hn j
  rwa [card_sdiff ((hsub A ha).trans (hb A ha)),card_pair huv.ne] at h

theorem span_pairs (hF : Admissible n F) (hn : n-1 ≤ N) (j : ℕ) :
    PairPrice F (fun A => min j (deficit A)) (spanCorrection N j) := by
  intro S x y U hs hne hp hb
  have hf : S ⊆ F := hs.trans (filter_subset _ _)
  rcases lt_or_gt_of_ne hne with h|h
  · rw [contactGap,Nat.sub_eq_zero_of_le h.le,zero_add]
    exact span_ordered hF hf h hp hb hn j
  · rw [contactGap,Nat.sub_eq_zero_of_le h.le,add_zero]
    exact span_ordered hF hf h (fun A ha => (hp A ha).symm) hb hn j

#print axioms Bridge.span_budget
#print axioms Bridge.side_slot
#print axioms Bridge.loose_count
#print axioms Bridge.span_row
#print axioms Bridge.span_progression
#print axioms span_pairs
end Erdos272.Nonstarred.Cutoff820.AllOrders
