import Nonstarred.Cutoff820.ExteriorReserves

namespace Erdos272.Nonstarred.Cutoff820

open Finset

private theorem gcd_label_four {u v g z : ℕ} {A : Finset ℕ}
    (hgap : v-u = 12*g) (h : ExteriorWitness A u v (3*g) z) :
    (v-u).gcd (offsetMagnitude u z) = 6*g ∨
      (v-u).gcd (offsetMagnitude u z) = 12*g := by
  let e := (v-u).gcd (offsetMagnitude u z)
  have hg : 0 < g := by have := h.step_pos; omega
  have hde : 3*g ∣ e := Nat.dvd_gcd h.step_dvd h.offset_dvd
  have hem : e ∣ 12*g := hgap ▸ Nat.gcd_dvd_left _ _
  obtain ⟨i,hi⟩ := hde
  obtain ⟨j,hj⟩ := hem
  have hfac : 12 = 3*(i*j) := by
    apply (Nat.mul_left_inj hg.ne').mp
    calc
      12*g = e*j := hj
      _ = (3*(i*j))*g := by rw [hi]; ring
  have hprod : i*j = 4 := by omega
  have hd : i ∣ 4 := ⟨j,hprod.symm⟩
  have hle : i ≤ 4 := Nat.le_of_dvd (by decide) hd
  have hgt : 3*g < e := h.gcd_gt
  have hi' : 2 ≤ i := by
    by_contra! hlt
    have hle' := Nat.mul_le_mul_left (3*g) (show i ≤ 1 by omega)
    rw [Nat.mul_one,← hi] at hle'
    omega
  interval_cases i
  · left; simpa only [show 3*g*2 = 6*g by ring] using hi
  · exact ((by decide : ¬ 3 ∣ 4) hd).elim
  · right; simpa only [show 3*g*4 = 12*g by ring] using hi

theorem quotient_three_obstruction_excludes_quotient_six_run {n u v g : ℕ}
    {F : Finset (Finset ℕ)} {A B : Finset ℕ} (hF : Admissible n F)
    (hA : A ∈ F) (hB : B ∈ F) (hne : A ≠ B) (hgap : v-u = 12*g)
    (hdef : DefectiveTriple A u (u+4*g) (u+6*g))
    (hrun : positiveRun B u v (2*g)) : False := by
  have hu : u < u+4*g := hdef.1
  have huB : u ∈ B := hrun _ (mem_Icc.mpr ⟨le_rfl,by omega⟩) (by simp)
  have h4 : u+4*g ∈ B := hrun _ (mem_Icc.mpr ⟨by omega,by omega⟩)
    (by rw [Nat.add_sub_cancel_left]; exact ⟨2,by ring⟩)
  have h6 : u+6*g ∈ B := hrun _ (mem_Icc.mpr ⟨by omega,by omega⟩)
    (by rw [Nat.add_sub_cancel_left]; exact ⟨3,by ring⟩)
  exact defectiveTriple_private hF.1.1 hA hB hne hdef ⟨huB,h4,h6⟩

/-- The two incomparable exterior classes can share the outside board at a combined
cost of four interior sites. Only the class of step `2*g` can use a fifth slot
for a prime obstruction. -/
theorem quotient_four_six_exterior_count {n u v g : ℕ} {F X Y : Finset (Finset ℕ)}
    {U : Finset ℕ} {x y : Finset ℕ → ℕ} (hF : Admissible n F) (huv : u < v)
    (hgap : v-u = 12*g) (hXF : X ⊆ F) (hYF : Y ⊆ F)
    (hX : ∀ A ∈ X, ExteriorWitness A u v (3*g) (x A))
    (hY : ∀ A ∈ Y, ExteriorWitness A u v (2*g) (y A))
    (hU : ∀ A ∈ X ∪ Y, A ⊆ U)
    (hpair : ∀ A ∈ X ∪ Y, u ∈ A ∧ v ∈ A)
    (hno : ∀ A ∈ X ∪ Y, ¬ PairHasDefect A u v) :
    X.card+Y.card ≤ (U.filter fun z => z < u ∨ v < z).card+4 := by
  classical
  let label := fun z => (v-u).gcd (offsetMagnitude u z)
  let free := fun z => z < u ∧ label z = 6*g
  let L := X.filter (fun A => free (x A))
  let R := Y.filter (fun A => ¬ free (y A))
  have hL : L ⊆ X := filter_subset _ _
  have hR : R ⊆ Y := filter_subset _ _
  have hprivX A (hA : A ∈ X) B (hB : B ∈ X)
      (hs : (x A < u ↔ x B < u)) (he : label (x A) = label (x B)) : A = B :=
    same_side_same_gcd_exterior_private hF (hXF hA) (hXF hB) huv
      (hpair A (mem_union_left _ hA)).1 (hpair A (mem_union_left _ hA)).2
      (hpair B (mem_union_left _ hB)).1 (hpair B (mem_union_left _ hB)).2
      (hno A (mem_union_left _ hA)) (hno B (mem_union_left _ hB)) (hX A hA) (hX B hB) hs he
  have hprivY A (hA : A ∈ Y) B (hB : B ∈ Y)
      (hs : (y A < u ↔ y B < u)) (he : label (y A) = label (y B)) : A = B :=
    same_side_same_gcd_exterior_private hF (hYF hA) (hYF hB) huv
      (hpair A (mem_union_right _ hA)).1 (hpair A (mem_union_right _ hA)).2
      (hpair B (mem_union_right _ hB)).1 (hpair B (mem_union_right _ hB)).2
      (hno A (mem_union_right _ hA)) (hno B (mem_union_right _ hB)) (hY A hA) (hY B hB) hs he
  have hout : L.card+R.card ≤ (U.filter fun z => z < u ∨ v < z).card := by
    rw [← card_disjSum]
    apply card_le_card_of_injOn (Sum.elim x y)
    · intro a ha
      cases a with
      | inl A =>
        have hA := hL (inl_mem_disjSum.mp ha)
        exact mem_filter.mpr ⟨hU A (mem_union_left _ hA) (hX A hA).site_mem,(hX A hA).outside⟩
      | inr A =>
        have hA := hR (inr_mem_disjSum.mp ha)
        exact mem_filter.mpr ⟨hU A (mem_union_right _ hA) (hY A hA).site_mem,(hY A hA).outside⟩
    · intro a ha b hb he
      cases a with
      | inl A =>
        have hl := (mem_filter.mp (inl_mem_disjSum.mp ha)).2
        cases b with
        | inl B =>
          change x A = x B at he
          exact congrArg Sum.inl (hprivX A (hL (inl_mem_disjSum.mp ha))
            B (hL (inl_mem_disjSum.mp hb)) (by rw [he]) (by rw [he]))
        | inr B =>
          have hr := (mem_filter.mp (inr_mem_disjSum.mp hb)).2
          change x A = y B at he
          exact (hr (he ▸ hl)).elim
      | inr A =>
        cases b with
        | inl B =>
          have hr := (mem_filter.mp (inr_mem_disjSum.mp ha)).2
          have hl := (mem_filter.mp (inl_mem_disjSum.mp hb)).2
          change y A = x B at he
          exact (hr (he.symm ▸ hl)).elim
        | inr B =>
          change y A = y B at he
          exact congrArg Sum.inr (hprivY A (hR (inr_mem_disjSum.mp ha))
            B (hR (inr_mem_disjSum.mp hb)) (by rw [he]) (by rw [he]))
  have hx : (X \ L).card ≤ 3 := by
    let T : Finset (Bool × ℕ) := {(false,6*g),(false,12*g),(true,12*g)}
    have hT : T.card ≤ 3 := by
      dsimp [T]
      refine (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1 |>.trans ?_)
      rw [card_singleton]
    refine (card_le_card_of_injOn (fun A => (decide (x A < u),label (x A))) ?_ ?_).trans hT
    · intro A hA
      obtain ⟨hAX,hn⟩ := mem_sdiff.mp hA
      have hnf : ¬ free (x A) := fun h => hn (mem_filter.mpr ⟨hAX,h⟩)
      rcases gcd_label_four hgap (hX A hAX) with he | he <;> change label (x A) = _ at he
      · have hs : ¬ x A < u := fun h => hnf ⟨h,he⟩
        simp [T,hs,he]
      · by_cases hs : x A < u <;> simp [T,hs,he]
    · intro A hA B hB he
      exact hprivX A (mem_sdiff.mp hA).1 B (mem_sdiff.mp hB).1
        (by simpa only [decide_eq_decide] using congrArg Prod.fst he) (congrArg Prod.snd he)
  have hy : (Y \ R).card ≤ 1 := by
    apply card_le_one.mpr
    intro A hA B hB
    obtain ⟨ha,hna⟩ := mem_sdiff.mp hA
    obtain ⟨hb,hnb⟩ := mem_sdiff.mp hB
    have hfa : free (y A) := Classical.byContradiction (fun h => hna (mem_filter.mpr ⟨ha,h⟩))
    have hfb : free (y B) := Classical.byContradiction (fun h => hnb (mem_filter.mpr ⟨hb,h⟩))
    exact hprivY A ha B hb ⟨fun _ => hfb.1,fun _ => hfa.1⟩ (hfa.2.trans hfb.2.symm)
  have hsplitX := card_sdiff_add_card_eq_card hL
  have hsplitY := card_sdiff_add_card_eq_card hR
  omega

/-- If both classes occur, their two primitive pairs and shared midpoint pay for
the reserved exterior witnesses and one possible additional interior row. -/
theorem quotient_four_six_with_interior_slot {n u v g : ℕ} {F X Y : Finset (Finset ℕ)}
    {U : Finset ℕ} {x y : Finset ℕ → ℕ} (hF : Admissible n F) (huv : u < v)
    (hgap : v-u = 12*g) (hXF : X ⊆ F) (hYF : Y ⊆ F)
    (hX : ∀ A ∈ X, ExteriorWitness A u v (3*g) (x A))
    (hY : ∀ A ∈ Y, ExteriorWitness A u v (2*g) (y A))
    (hU : ∀ A ∈ X ∪ Y, A ⊆ U) (hpair : ∀ A ∈ X ∪ Y, u ∈ A ∧ v ∈ A)
    (hno : ∀ A ∈ X ∪ Y, ¬ PairHasDefect A u v) (hneX : X.Nonempty) (hneY : Y.Nonempty) :
    X.card+Y.card+1 ≤ U.card-2 := by
  obtain ⟨A,hA⟩ := hneX
  obtain ⟨B,hB⟩ := hneY
  have hg : 0 < g := by omega
  let Q := (U.erase u).erase v
  let O := U.filter fun z => z < u ∨ v < z
  let J : Finset ℕ := {2,3,6,9,10}
  let I := J.image (fun k => u+k*g)
  have hO : O ⊆ Q := by
    intro z hz
    obtain ⟨hzu,hout⟩ := mem_filter.mp hz
    have h₁ : z ≠ u := by rcases hout with h | h <;> omega
    have h₂ : z ≠ v := by rcases hout with h | h <;> omega
    exact mem_erase.mpr ⟨h₂,mem_erase.mpr ⟨h₁,hzu⟩⟩
  have hI : ∀ z ∈ I, u < z ∧ z < v ∧ z ∈ U := by
    intro z hz
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    simp only [J,mem_insert,mem_singleton] at hk
    have hm (k : ℕ) (hl : 0 < k*g) (hup : k*g < 12*g)
        (hdiv : 3*g ∣ k*g ∨ 2*g ∣ k*g) : u < u+k*g ∧ u+k*g < v ∧ u+k*g ∈ U := by
      refine ⟨by omega,by omega,?_⟩
      have hiz : u+k*g ∈ Icc u v := mem_Icc.mpr ⟨by omega,by omega⟩
      rcases hdiv with h | h
      · exact hU A (mem_union_left _ hA) ((hX A hA).run _ hiz (by rwa [Nat.add_sub_cancel_left]))
      · exact hU B (mem_union_right _ hB) ((hY B hB).run _ hiz (by rwa [Nat.add_sub_cancel_left]))
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact hm _ (by omega) (by omega) (Or.inr (dvd_refl _))
    · exact hm _ (by omega) (by omega) (Or.inl (dvd_refl _))
    · exact hm _ (by omega) (by omega) (Or.inl ⟨2,by ring⟩)
    · exact hm _ (by omega) (by omega) (Or.inl ⟨3,by ring⟩)
    · exact hm _ (by omega) (by omega) (Or.inr ⟨5,by ring⟩)
  have hIQ : I ⊆ Q := by
    intro z hz
    obtain ⟨hl,hr,hm⟩ := hI z hz
    exact mem_erase.mpr ⟨hr.ne,mem_erase.mpr ⟨hl.ne',hm⟩⟩
  have hsep : Disjoint O I := by
    rw [disjoint_left]
    intro z hzO hzI
    have ⟨hl,hr,_⟩ := hI z hzI
    rcases (mem_filter.mp hzO).2 with h | h <;> omega
  have hIcard : I.card = 5 := by
    change (J.image _).card = 5
    rw [card_image_of_injective]
    · decide
    · intro a b he
      exact (Nat.mul_left_inj hg.ne').mp (Nat.add_left_cancel he)
  have hcount := card_le_card (union_subset hO hIQ)
  rw [card_union_of_disjoint hsep,hIcard] at hcount
  have hQu : u ∈ U := hU A (mem_union_left _ hA) (hpair A (mem_union_left _ hA)).1
  have hQv : v ∈ U := hU A (mem_union_left _ hA) (hpair A (mem_union_left _ hA)).2
  have hQcard : Q.card = U.card-2 := by
    dsimp [Q]
    rw [card_erase_of_mem (mem_erase.mpr ⟨huv.ne',hQv⟩),card_erase_of_mem hQu]
    omega
  have hout := quotient_four_six_exterior_count hF huv hgap hXF hYF hX hY hU hpair hno
  change X.card+Y.card ≤ O.card+4 at hout
  omega

abbrev TwelveSlot := ℕ × Option (Bool × ℕ)

private def exteriorTwelveSlots (d : ℕ) (labels : Finset ℕ) : Finset TwelveSlot :=
  ((univ : Finset Bool) ×ˢ labels).image (fun slot => (d,some slot))

/-- The possible normalized slots when the quotient classes divide twelve. -/
def twelveSlots (hasSix : Bool) : Finset TwelveSlot :=
  exteriorTwelveSlots 1 {2,3,4,6,12} ∪ {(1,none)} ∪ exteriorTwelveSlots 3 {6,12} ∪
    exteriorTwelveSlots 4 {12} ∪ exteriorTwelveSlots 6 {12} ∪
    (if hasSix then exteriorTwelveSlots 2 {4,6,12} ∪ {(2,none)} else {(4,none)})

/-- An interior offset for a reserved slot, or the original exterior site if
the output is `none`. The boolean is true on the left. -/
def twelveInteriorCharge (hasSix : Bool) : TwelveSlot → Option ℕ
  | (1, none) => some 1
  | (2, none) => some 10
  | (2, some (true,6)) => some 2
  | (3, some (false,6)) => if hasSix then some 3 else none
  | (3, some (true,12)) => if hasSix then some 9 else some 3
  | (3, some (false,12)) => if hasSix then some 6 else some 9
  | (4, none) => some 8
  | (4, some (true,12)) => if hasSix then some 4 else none
  | (4, some (false,12)) => if hasSix then some 8 else some 4
  | (6, some (true,12)) => if hasSix then none else some 6
  | _ => none

theorem twelve_interior_charges_valid (hasSix : Bool) :
    ∀ s ∈ twelveSlots hasSix, ∀ k ∈ Icc 1 11,
      twelveInteriorCharge hasSix s = some k → s.1 ∣ k := by
  cases hasSix <;> decide

theorem twelve_interior_charges_injective (hasSix : Bool) :
    ∀ s ∈ twelveSlots hasSix, ∀ t ∈ twelveSlots hasSix,
      (twelveInteriorCharge hasSix s).isSome →
      twelveInteriorCharge hasSix s = twelveInteriorCharge hasSix t → s = t := by
  cases hasSix <;> decide

theorem twelve_free_slots_comparable (hasSix : Bool) :
    ∀ s ∈ twelveSlots hasSix, ∀ t ∈ twelveSlots hasSix,
      twelveInteriorCharge hasSix s = none → twelveInteriorCharge hasSix t = none →
      s.2 = t.2 → s.1 ∣ t.1 ∨ t.1 ∣ s.1 := by
  cases hasSix <;> decide

private instance (hasSix : Bool) (s : TwelveSlot) : Decidable
    (match twelveInteriorCharge hasSix s with
      | some k => k ∈ Icc 1 11
      | none => s.2.isSome = true) := by
  split <;> infer_instance

private theorem twelve_charge_range (hasSix : Bool) :
    ∀ s ∈ twelveSlots hasSix,
      match twelveInteriorCharge hasSix s with
      | some k => k ∈ Icc 1 11
      | none => s.2.isSome := by
  cases hasSix <;> decide

private theorem exterior_twelve_slot (hasSix side : Bool) :
    ∀ d ∈ (12 : ℕ).divisors, ∀ e ∈ (12 : ℕ).divisors,
      d < e → d ∣ e → (d = 2 → hasSix = true) → (d,some (side,e)) ∈ twelveSlots hasSix := by
  cases hasSix <;> cases side <;> decide

private theorem prime_dvd_twelve {p : ℕ} (hp : p.Prime) (hd : p ∣ 12) : p = 2 ∨ p = 3 := by
  rw [show 12=2^2*3 by decide] at hd
  rcases hp.dvd_mul.mp hd with h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)

private theorem twelve_defect_with_step_two {u v g : ℕ} {A : Finset ℕ}
    (huv : u < v) (hm : v-u = 12*g) (hdef : DefectiveTriple A u (u+4*g) (u+6*g))
    (hr : positiveRun A u v (2*g)) : False := by
  apply hdef.2.2.2.2.2
  intro z hz
  obtain ⟨hz,hdiv⟩ := mem_filter.mp hz
  obtain ⟨hl,hh⟩ := mem_Icc.mp hz
  change (u+4*g-u).gcd (u+6*g-u) ∣ z-u at hdiv
  rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,Nat.gcd_mul_right] at hdiv
  exact hr z (mem_Icc.mpr ⟨hl,by omega⟩) hdiv

private structure TwelveWitness (A : Finset ℕ) (u v g : ℕ) (s : TwelveSlot) (z : ℕ) : Prop where
  run : positiveRun A u v (s.1*g)
  kind : match s.2 with
    | none => DefectiveTriple A u (u+s.1*g) (u+((s.1*g)/2)*3)
    | some (side,e) => ExteriorWitness A u v (s.1*g) z ∧
        decide (z < u) = side ∧ (v-u).gcd (offsetMagnitude u z) = e*g

private theorem twelve_scaled_reserve {n u v g : ℕ} {F P : Finset (Finset ℕ)}
    {available : Finset ℕ} {d x y : Finset ℕ → ℕ}
    (hF : Admissible n F) (hPF : P ⊆ F) (huv : u < v) (hm : v-u = 12*g)
    (hpair : ∀ A ∈ P, u ∈ A ∧ v ∈ A)
    (hdata : ∀ A ∈ P, ¬PairHasDefect A u v ∧ g ∣ d A ∧
      (RunsGcdClosed A u v → ExteriorWitness A u v (d A) (x A)) ∧
      (¬RunsGcdClosed A u v → InteriorWitness A u v (d A) (x A) (y A)))
    (havailable : ∀ A ∈ P, ∀ z ∈ A, z ≠ u → z ≠ v → z ∈ available) :
    P.card ≤ (available.filter (fun z => g ∣ offsetMagnitude u z)).card := by
  classical
  have hg : 0 < g := by omega
  have hno A (hA : A ∈ P) := (hdata A hA).1
  let hasSix := decide (∃ B ∈ P, positiveRun B u v (2*g))
  have key A : ∃ s z, A ∈ P → s ∈ twelveSlots hasSix ∧ TwelveWitness A u v g s z := by
    by_cases hA : A ∈ P
    · have hdg := (hdata A hA).2.1
      obtain ⟨t,ht⟩ := hdg
      have ht' : d A = t*g := by simpa only [Nat.mul_comm] using ht
      by_cases hc : RunsGcdClosed A u v
      · have hw := (hdata A hA).2.2.1 hc
        rw [ht'] at hw
        let e := (v-u).gcd (offsetMagnitude u (x A))
        have hge : g ∣ e := (dvd_mul_left g t).trans (Nat.dvd_gcd hw.step_dvd hw.offset_dvd)
        obtain ⟨j,hj⟩ := hge
        have hj' : e = j*g := by simpa only [Nat.mul_comm] using hj
        have ht12 := hw.step_dvd
        have hj12 : e ∣ v-u := Nat.gcd_dvd_left _ _
        have htj : t*g ∣ e := Nat.dvd_gcd hw.step_dvd hw.offset_dvd
        have hlt : t*g < e := hw.gcd_gt
        rw [hm] at ht12
        rw [hm,hj'] at hj12
        rw [hj'] at htj hlt
        have hlt' : t < j := (Nat.mul_lt_mul_right hg).mp hlt
        have hs : t = 2 → hasSix = true := fun h => decide_eq_true ⟨A,hA,h ▸ hw.run⟩
        refine ⟨(t,some (decide (x A < u),j)),x A,fun _ => ⟨?_,⟨hw.run,hw,rfl,hj'⟩⟩⟩
        exact exterior_twelve_slot hasSix _ t
          (Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_right hg ht12,by decide⟩) j
          (Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_right hg hj12,by decide⟩)
          hlt' (Nat.dvd_of_mul_dvd_mul_right hg htj) hs
      · have hw := (hdata A hA).2.2.2 hc
        rw [ht'] at hw
        have hdq : (t*g)*y A ∣ v-u := by
          have hdiv := Nat.mul_dvd_mul_right hw.prime_dvd (t*g)
          rw [Nat.div_mul_cancel hw.step_dvd] at hdiv
          simpa only [Nat.mul_comm] using hdiv
        have hd12 : (t*y A) ∣ 12 := by
          rw [hm, show t*g*y A=(t*y A)*g by ac_rfl] at hdq
          exact Nat.dvd_of_mul_dvd_mul_right hg hdq
        have hq := prime_dvd_twelve hw.prime_q ((dvd_mul_left (y A) t).trans hd12)
        have hlt := hw.ordered
        have hp := hw.prime_p.two_le
        have hq3 : y A = 3 := by omega
        have hp2 : x A = 2 := by omega
        have ht4 : t ∣ 4 := by
          rw [hq3,show 12=4*3 by decide] at hd12
          exact Nat.dvd_of_mul_dvd_mul_right (by decide) hd12
        have htCases : t = 1 ∨ t = 2 ∨ t = 4 := by
          have hpos : 0 < t := Nat.pos_of_dvd_of_pos ht4 (by decide)
          have hle : t ≤ 4 := Nat.le_of_dvd (by decide) ht4
          interval_cases t <;> first | decide | exact ((by decide : ¬ 3 ∣ 4) ht4).elim
        have hdef := hw.triple
        rw [hp2,hq3] at hdef
        refine ⟨(t,none),0,fun _ => ⟨?_,⟨hw.run,hdef⟩⟩⟩
        rcases htCases with rfl | rfl | rfl
        · simp [twelveSlots]
        · have hs : hasSix = true := decide_eq_true ⟨A,hA,hw.run⟩
          simp [twelveSlots,hs]
        · have he : (4*g)/2*3 = 6*g := by omega
          rw [he] at hdef
          have hs : hasSix = false := by
            apply decide_eq_false
            rintro ⟨B,hB,hBr⟩
            by_cases he : A = B
            · exact twelve_defect_with_step_two huv hm hdef (he.symm ▸ hBr)
            · exact quotient_three_obstruction_excludes_quotient_six_run hF
                (hPF hA) (hPF hB) he hm hdef hBr
          simp [twelveSlots,hs]
    · exact ⟨(0,none),0,fun h => (hA h).elim⟩
  choose s z hs using key
  let out := fun A => twelveInteriorCharge hasSix (s A)
  let f := fun A => (out A).elim (z A) (fun k => u+k*g)
  have ho A (hA : A ∈ P) k (he : out A = some k) : k ∈ Icc 1 11 := by
    have hr := twelve_charge_range hasSix _ (hs A hA).1
    change twelveInteriorCharge hasSix (s A) = some k at he
    rwa [he] at hr
  have hout A (hA : A ∈ P) (ho : out A = none) :
      ∃ side e, (s A).2 = some (side,e) ∧ ExteriorWitness A u v ((s A).1*g) (z A) ∧
        decide (z A < u) = side ∧ (v-u).gcd (offsetMagnitude u (z A)) = e*g := by
    have hr := twelve_charge_range hasSix _ (hs A hA).1
    change twelveInteriorCharge hasSix (s A) = none at ho
    rw [ho] at hr
    cases he : (s A).2 with
    | none => simp [he] at hr
    | some t =>
      obtain ⟨side,e⟩ := t
      have hw := (hs A hA).2.kind
      rw [he] at hw
      exact ⟨side,e,rfl,hw⟩
  have hin A (hA : A ∈ P) k (he : out A = some k) : u < u+k*g ∧ u+k*g < v ∧ u+k*g ∈ A := by
    obtain ⟨hl,hr⟩ := mem_Icc.mp (ho A hA k he)
    have hd := twelve_interior_charges_valid hasSix _ (hs A hA).1 _ (mem_Icc.mpr ⟨hl,hr⟩) he
    have hkg := Nat.mul_pos (show 0 < k by omega) hg
    have htop := Nat.mul_lt_mul_of_pos_right (show k < 12 by omega) hg
    refine ⟨by omega,by omega,(hs A hA).2.run _ (mem_Icc.mpr ⟨by omega,by omega⟩) ?_⟩
    rw [Nat.add_sub_cancel_left]
    exact Nat.mul_dvd_mul_right hd g
  apply card_le_card_of_injOn f
  · intro A hA
    have hh : f A ∈ A ∧ f A ≠ u ∧ f A ≠ v ∧ g ∣ offsetMagnitude u (f A) := by
        cases he : out A with
        | none =>
          obtain ⟨_,_,_,hw,_,_⟩ := hout A hA he
          simpa only [f,he,Option.elim_none] using
            show z A ∈ A ∧ z A ≠ u ∧ z A ≠ v ∧ g ∣ offsetMagnitude u (z A) from
              ⟨hw.site_mem,by rcases hw.outside with h | h <;> omega,
                by rcases hw.outside with h | h <;> omega,(dvd_mul_left g _).trans hw.offset_dvd⟩
        | some k =>
          obtain ⟨hl,hr,hmem⟩ := hin A hA k he
          rw [show f A = u+k*g by simp only [f,he,Option.elim_some]]
          exact ⟨hmem,hl.ne',hr.ne,by
            rw [right_offset hl.le,Nat.add_sub_cancel_left]
            exact dvd_mul_left g k⟩
    exact mem_filter.mpr ⟨havailable A hA _ hh.1 hh.2.1 hh.2.2.1,hh.2.2.2⟩
  · intro A hA B hB he
    change (out A).elim (z A) (fun k => u+k*g) = (out B).elim (z B) (fun k => u+k*g) at he
    cases ha : out A <;> cases hb : out B
    · simp only [ha,hb,Option.elim_none] at he
      obtain ⟨sa,ea,ha',haW,haSide,haGcd⟩ := hout A hA ha
      obtain ⟨sb,eb,hb',hbW,hbSide,hbGcd⟩ := hout B hB hb
      have hs' : (s A).2 = (s B).2 := by
        rw [he] at haSide haGcd
        have he' : ea = eb := (Nat.mul_left_inj hg.ne').mp (haGcd.symm.trans hbGcd)
        rw [ha',hb',he',← haSide,← hbSide]
      have hd := twelve_free_slots_comparable hasSix _ (hs A hA).1 _ (hs B hB).1 ha hb hs'
      apply Classical.byContradiction
      intro hne
      rw [he] at haW
      obtain ⟨h₁,h₂⟩ := exterior_witness_collision_incomparable hF
        (hPF hA) (hPF hB) huv (hpair A hA).1 (hpair B hB).1 haW hbW hne
      exact hd.elim (fun h => h₁ (Nat.mul_dvd_mul_right h g)) (fun h => h₂ (Nat.mul_dvd_mul_right h g))
    · rename_i k
      simp only [ha,hb,Option.elim_none,Option.elim_some] at he
      obtain ⟨_,_,_,hw,_,_⟩ := hout A hA ha
      obtain ⟨hl,hr,_⟩ := hin B hB k hb
      rcases hw.outside with h | h <;> omega
    · rename_i k
      simp only [ha,hb,Option.elim_none,Option.elim_some] at he
      obtain ⟨_,_,_,hw,_,_⟩ := hout B hB hb
      obtain ⟨hl,hr,_⟩ := hin A hA k ha
      rcases hw.outside with h | h <;> omega
    · rename_i k l
      simp only [ha,hb,Option.elim_some] at he
      have he' : k = l := (Nat.mul_left_inj hg.ne').mp (Nat.add_left_cancel he)
      have hab : s A = s B := twelve_interior_charges_injective hasSix
        _ (hs A hA).1 _ (hs B hB).1 (by change (out A).isSome; simp [ha])
        (by change out A = out B; rw [ha,hb,he'])
      have hAk := (hs A hA).2.kind
      have hBk := (hs B hB).2.kind
      rw [← hab] at hBk
      cases hk : (s A).2 with
      | none =>
        rw [hk] at hAk hBk
        apply Classical.byContradiction
        intro hn
        exact defectiveTriple_private hF.1.1 (hPF hA) (hPF hB) hn hAk
          ⟨hBk.2.2.1,hBk.2.2.2.1,hBk.2.2.2.2.1⟩
      | some t =>
        obtain ⟨side,e⟩ := t
        rw [hk] at hAk hBk
        exact same_side_same_gcd_exterior_private hF (hPF hA) (hPF hB)
          huv (hpair A hA).1 (hpair A hA).2
          (hpair B hB).1 (hpair B hB).2 (hno A hA) (hno B hB)
          hAk.1 hBk.1 (by simpa only [decide_eq_decide] using hAk.2.1.trans hBk.2.1.symm)
          (hAk.2.2.trans hBk.2.2.symm)
/-- At gap `12*g`, the quotients dividing twelve use the scaled twelve-site
routing. Each other quotient can pay separately out of its primitive sites. -/
theorem fixed_pair_gap_multiple_twelve_with_paid_quotients {n u v g : ℕ}
    {U : Finset ℕ} {F S : Finset (Finset ℕ)} (hF : Admissible n F) (hSF : S ⊆ F)
    (huv : u < v) (hm : v-u = 12*g) (hu : u ∈ U) (hv : v ∈ U)
    (hU : ∀ A ∈ S, A ⊆ U) (hpair : ∀ A ∈ S, u ∈ A ∧ v ∈ A)
    (hNA : ∀ A ∈ S, ¬NonemptyAP A)
    (hcapacity : ∀ d : ℕ, d ∣ v-u → 1 < (v-u)/d → ¬g ∣ d →
      sidedRunSlotCapacity (fun _ => ∅) ((v-u)/d) ≤ ((v-u)/d).totient) :
    S.card ≤ U.card-2 := by
  refine fixed_pair_with_separate_run_reserves (special := fun d => g ∣ d)
    (reserve := fun z => g ∣ offsetMagnitude u z) (free := fun _ => ∅)
    (catalogue := primeRunSlots) hF hSF huv hu hv hU hpair hNA ?_ ?_ hcapacity ?_ ?_ ?_
  · simp
  · intro d p q _ hp hq hlt _ hqdiv hpos
    exact mem_sigma.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,hqdiv,by omega⟩,
      mem_filter.mpr ⟨mem_Ico.mpr ⟨hp.two_le,hlt⟩,hp⟩⟩
  · intro d z hnd hgcd hdiv
    apply hnd
    rw [← hgcd]
    apply Nat.dvd_gcd (hm ▸ dvd_mul_left g 12)
    by_cases h : u ≤ z
    · simpa only [right_offset h] using hdiv
    · rw [Nat.sub_eq_zero_of_le (by omega)]
      exact dvd_zero _
  · simp
  · intro P available d x y hPS hdata hp
    exact twelve_scaled_reserve hF (hPS.trans hSF) huv hm
      (fun A hA => hpair A (hPS hA)) hdata hp

theorem fixed_pair_gap_twelve_board_bound {n u v : ℕ} {U : Finset ℕ} {F S : Finset (Finset ℕ)}
    (hF : Admissible n F) (hSF : S ⊆ F) (huv : u < v) (hm : v-u = 12)
    (hu : u ∈ U) (hv : v ∈ U) (hU : ∀ A ∈ S, A ⊆ U)
    (hpair : ∀ A ∈ S, u ∈ A ∧ v ∈ A) (hNA : ∀ A ∈ S, ¬ NonemptyAP A) :
    S.card ≤ U.card-2 := by
  apply fixed_pair_gap_multiple_twelve_with_paid_quotients (g := 1)
    hF hSF huv (by simpa only [Nat.mul_one] using hm) hu hv hU hpair hNA
  simp

#print axioms fixed_pair_gap_multiple_twelve_with_paid_quotients
#print axioms fixed_pair_gap_twelve_board_bound
#print axioms twelve_interior_charges_valid
#print axioms twelve_interior_charges_injective
#print axioms twelve_free_slots_comparable
#print axioms quotient_four_six_with_interior_slot
#print axioms quotient_four_six_exterior_count
#print axioms quotient_three_obstruction_excludes_quotient_six_run

end Erdos272.Nonstarred.Cutoff820
