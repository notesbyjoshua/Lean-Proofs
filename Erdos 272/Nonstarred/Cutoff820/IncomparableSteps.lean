import Nonstarred.Cutoff820.FixedGap
import Mathlib.Data.Nat.Totient

namespace Erdos272.Nonstarred.Cutoff820

open Finset

private theorem sum_prime_slots_le_totient {b : ℕ} (hb : b ≠ 0) :
    (∑ q ∈ b.primeFactors, (q-2)) ≤ b.totient := by
  have hprod (T : Finset ℕ) (hT : ∀ q ∈ T, 2 ≤ q) :
      (∑ q ∈ T, (q-2)) + 1 ≤ ∏ q ∈ T, (q-1) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert q T hq ih =>
        rw [sum_insert hq,prod_insert hq]
        have hq' := hT q (mem_insert_self _ _)
        have ht := ih (fun r hr => hT r (mem_insert_of_mem hr))
        have h := Nat.mul_le_mul_left (q-1) ht
        rw [Nat.mul_add,Nat.mul_one] at h
        have h' := Nat.le_mul_of_pos_left (∑ q ∈ T, (q-2)) (show 0 < q-1 by omega)
        omega
  calc
    _ ≤ ∏ q ∈ b.primeFactors, (q-1) :=
      (Nat.le_succ _).trans (hprod _ (fun q hq => (Nat.prime_of_mem_primeFactors hq).two_le))
    _ ≤ b.totient := by
      rw [Nat.totient_eq_prod_factorization hb]
      change _ ≤ ∏ q ∈ b.factorization.support, q^(b.factorization q-1)*(q-1)
      rw [Nat.support_factorization]
      apply prod_le_prod'
      intro q hq
      exact Nat.le_mul_of_pos_left _ (pow_pos (Nat.prime_of_mem_primeFactors hq).pos _)

private def obstructionSlots (b : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  b.primeFactors.sigma (fun q => Ico 2 q)

private theorem obstructionSlots_card_le {b : ℕ} (hb : b ≠ 0) :
    (obstructionSlots b).card ≤ b.totient := by
  rw [obstructionSlots,card_sigma]
  simpa only [Nat.card_Ico] using sum_prime_slots_le_totient hb

private def primitiveRunSites (u m d : ℕ) : Finset ℕ :=
  ((range (m/d)).filter (Nat.Coprime (m/d))).image (fun i => u+i*d)

private theorem primitiveRunSites_card {u m d : ℕ} (hd : 0 < d) :
    (primitiveRunSites u m d).card = (m/d).totient := by
  rw [primitiveRunSites,card_image_of_injective, Nat.totient_eq_card_coprime]
  intro i j h
  exact (Nat.mul_left_inj hd.ne').mp (Nat.add_left_cancel h)

private theorem primitiveRunSites_spec {u m d z : ℕ} (hd : 0 < d) (hdm : d ∣ m)
    (hb : 1 < m/d) (hz : z ∈ primitiveRunSites u m d) :
    u < z ∧ z < u+m ∧ d ∣ z-u ∧ m.gcd (z-u) = d := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  obtain ⟨hi,hcop⟩ := mem_filter.mp hi
  have hi' := mem_range.mp hi
  have hi0 : i ≠ 0 := by
    intro he
    subst i
    have h := hcop.gcd_eq_one
    rw [Nat.gcd_zero_right] at h
    omega
  have hm : (m/d)*d = m := Nat.div_mul_cancel hdm
  have hlt := Nat.mul_lt_mul_of_pos_right hi' hd
  have hp := Nat.mul_pos (Nat.pos_of_ne_zero hi0) hd
  refine ⟨by omega,by omega,?_,?_⟩
  · rw [Nat.add_sub_cancel_left]
    exact dvd_mul_left _ _
  · rw [Nat.add_sub_cancel_left,← hm,Nat.gcd_mul_right,hcop.gcd_eq_one,one_mul]

theorem incomparable_run_reserve {n u v : ℕ} {U : Finset ℕ} {F S : Finset (Finset ℕ)}
    (hF : Admissible n F) (hSF : S ⊆ F) (huv : u < v)
    (hU : ∀ A ∈ S, A ⊆ U) (hpair : ∀ A ∈ S, u ∈ A ∧ v ∈ A)
    (hno : ∀ A ∈ S, ¬ hittingDefect A {v} u)
    (hgap : ∀ A ∈ S, ∃ d e : ℕ, d ∣ v-u ∧ e ∣ v-u ∧
      positiveRun A u v d ∧ positiveRun A u v e ∧ ¬ positiveRun A u v (d.gcd e)) :
    S.card ≤ (U ∩ Ioo u v).card := by
  classical
  let m := v-u
  have data A : ∃ g p q : ℕ, A ∈ S →
      0 < g ∧ p.Prime ∧ q.Prime ∧ p < q ∧ g*p*q ∣ m ∧
      DefectiveTriple A u (u+g*p) (u+g*q) := by
    by_cases hA : A ∈ S
    · obtain ⟨d,e,hd,he,hrd,hre,hmiss⟩ := hgap A hA
      obtain ⟨g,p,q,hg,hp,hq,hlt,hprod,_,_,hdef⟩ :=
        prime_obstruction_supplies_private_witness (hno A hA) (hpair A hA).1
          (hpair A hA).2 huv hrd hre hd he hmiss
      exact ⟨g,p,q,fun _ => ⟨hg,hp,hq,hlt,hprod,hdef⟩⟩
    · exact ⟨0,0,0,fun h => (hA h).elim⟩
  choose g p q h using data
  let d A := g A*p A
  let J := S.image d
  have hdata A (hA : A ∈ S) :
      0 < d A ∧ d A ∣ m ∧ 1 < m/d A ∧ q A ∣ m/d A ∧ positiveRun A u v (d A) := by
    obtain ⟨hg,hp,hq,_,hprod,hdef⟩ := h A hA
    have hd : 0 < d A := Nat.mul_pos hg hp.pos
    obtain ⟨j,hj⟩ := hprod
    have hfact : m = d A*(q A*j) := by change m = (g A*p A)*(q A*j); simpa [Nat.mul_assoc] using hj
    have hmd : m/d A = q A*j := by rw [hfact,Nat.mul_div_cancel_left _ hd]
    have hqdiv : q A ∣ m/d A := ⟨j,hmd⟩
    have hmpos : 0 < m := by dsimp [m]; omega
    have hdm : d A ∣ m := ⟨q A*j,hfact⟩
    have hquot := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hdm) hmpos
    have hqle := Nat.le_of_dvd hquot hqdiv
    have hdoff : offsetMagnitude u (u+g A*p A) = d A := by
      unfold offsetMagnitude
      change ((↑(u+g A*p A) : ℤ)-u).natAbs = g A*p A
      push_cast
      rw [add_sub_cancel_left]
      norm_cast
    have hrun := right_anchor_generated_run (hno A hA) (hpair A hA).1 (hpair A hA).2
      huv hdef.2.2.2.1
    rw [hdoff,Nat.gcd_eq_right_iff_dvd.mpr hdm] at hrun
    exact ⟨hd,hdm,lt_of_lt_of_le hq.one_lt hqle,hqdiv,hrun⟩
  have hcount : S.card ≤ (J.sigma (fun d => obstructionSlots (m/d))).card := by
    apply card_le_card_of_injOn
      (fun A => (⟨d A,⟨q A,p A⟩⟩ : Σ _ : ℕ, Σ _ : ℕ, ℕ))
    · intro A hA
      obtain ⟨_,hp,hq,hlt,_,_⟩ := h A hA
      obtain ⟨_,_,hb,hqdiv,_⟩ := hdata A hA
      exact mem_sigma.mpr ⟨mem_image_of_mem _ hA,mem_sigma.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hq,hqdiv,Nat.ne_of_gt (Nat.zero_lt_one.trans hb)⟩,mem_Ico.mpr ⟨hp.two_le,hlt⟩⟩⟩
    · intro A hA D hD he
      have hd : d A = d D := congrArg Sigma.fst he
      have hq : q A = q D := congrArg (fun x : Σ _ : ℕ, Σ _ : ℕ, ℕ => x.2.1) he
      have hp : p A = p D := congrArg (fun x : Σ _ : ℕ, Σ _ : ℕ, ℕ => x.2.2) he
      have hg : g A = g D := by
        change g A*p A = g D*p D at hd
        rw [← hp] at hd
        exact (Nat.mul_left_inj (h A hA).2.1.ne_zero).mp hd
      have hAdef := (h A hA).2.2.2.2.2
      have hDdef := (h D hD).2.2.2.2.2
      by_cases hn : A = D
      · exact hn
      · rw [← hg,← hp,← hq] at hDdef
        exact (defectiveTriple_private hF.1.1 (hSF hA) (hSF hD) hn hAdef
          ⟨(hpair D hD).1,hDdef.2.2.2.1,hDdef.2.2.2.2.1⟩).elim
  have hbudget : (J.sigma (fun d => obstructionSlots (m/d))).card ≤
      (J.sigma (primitiveRunSites u m)).card := by
    rw [card_sigma,card_sigma]
    apply sum_le_sum
    intro i hi
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hi
    obtain ⟨hd,_,hb,_,_⟩ := hdata A hA
    rw [primitiveRunSites_card hd]
    exact obstructionSlots_card_le (by omega)
  refine hcount.trans (hbudget.trans ?_)
  apply card_le_card_of_injOn (fun p : Σ _ : ℕ, ℕ => p.2)
  · rintro ⟨i,z⟩ hp
    obtain ⟨hi,hz⟩ := mem_sigma.mp hp
    obtain ⟨A,hA,he⟩ := mem_image.mp hi
    change d A = i at he
    subst i
    obtain ⟨hd,hdm,hb,_,hr⟩ := hdata A hA
    obtain ⟨hl,hu,hdiv,_⟩ := primitiveRunSites_spec hd hdm hb hz
    have hu' : z < v := by dsimp [m] at hu; omega
    exact mem_inter.mpr ⟨hU A hA (hr z (mem_Icc.mpr ⟨hl.le,hu'.le⟩) hdiv),mem_Ioo.mpr ⟨hl,hu'⟩⟩
  · rintro ⟨i,z⟩ hi ⟨j,w⟩ hj he
    change z = w at he
    subst w
    obtain ⟨hi,hz⟩ := mem_sigma.mp hi
    obtain ⟨hj,hw⟩ := mem_sigma.mp hj
    obtain ⟨A,hA,hi⟩ := mem_image.mp hi
    obtain ⟨D,hD,hj⟩ := mem_image.mp hj
    change d A = i at hi
    change d D = j at hj
    subst i
    subst j
    obtain ⟨ha,ham,hab,_,_⟩ := hdata A hA
    obtain ⟨hd,hdm,hdb,_,_⟩ := hdata D hD
    have he' := (primitiveRunSites_spec ha ham hab hz).2.2.2.symm.trans
      (primitiveRunSites_spec hd hdm hdb hw).2.2.2
    rw [he']

private theorem no_hitting_of_no_pair_defect {A : Finset ℕ} {u v : ℕ}
    (huv : u < v) (h : ¬ PairHasDefect A u v) : ¬ hittingDefect A {v} u := by
  rintro ⟨a,b,c,hd,hu,x,hx⟩
  have hv : v ∈ ({a,b,c} : Finset ℕ) := (mem_singleton.mp (mem_inter.mp hx).2) ▸ (mem_inter.mp hx).1
  have hab := hd.1
  have hbc := hd.2.1
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with h₁ | h₁ | h₁ <;> rcases hv with h₂ | h₂ | h₂ <;> try omega
  · subst u
    subst v
    exact h ⟨c,Or.inr (Or.inr hd)⟩
  · subst u
    subst v
    exact h ⟨b,Or.inr (Or.inl hd)⟩
  · subst u
    subst v
    exact h ⟨a,Or.inl hd⟩

private theorem bracketed_crooked_has_incomparable_runs {A : Finset ℕ} {u v : ℕ}
    (huv : u < v) (hu : u ∈ A) (hv : v ∈ A) (hsub : A ⊆ Icc u v)
    (hNA : ¬ NonemptyAP A) (hno : ¬ hittingDefect A {v} u) :
    ∃ d e : ℕ, d ∣ v-u ∧ e ∣ v-u ∧ positiveRun A u v d ∧ positiveRun A u v e ∧
      ¬ positiveRun A u v (d.gcd e) := by
  classical
  by_contra! hclosed
  let m := v-u
  let M := m.divisors.filter (positiveRun A u v)
  have hm : 0 < m := by dsimp [m]; omega
  have hM {d : ℕ} : d ∈ M ↔ d ∣ m ∧ positiveRun A u v d := by
    simp [M,Nat.mem_divisors,hm.ne']
  have hR x (hx : x ∈ A) : m.gcd (offsetMagnitude u x) ∈ M :=
    hM.mpr ⟨Nat.gcd_dvd_left _ _,right_anchor_generated_run hno hu hv huv hx⟩
  have hnM : M.Nonempty := ⟨_,hR u hu⟩
  let d := M.min' hnM
  obtain ⟨hd,hr⟩ := hM.mp (min'_mem M hnM)
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hm
  have hdv e (he : e ∈ M) : d ∣ e := by
    obtain ⟨hem,her⟩ := hM.mp he
    have hc := hclosed d e hd hem hr her
    have hle := min'_le M _ (hM.mpr ⟨(Nat.gcd_dvd_left d e).trans hd,hc⟩)
    have hg : d.gcd e = d := le_antisymm (Nat.gcd_le_left e hdpos) hle
    exact hg ▸ Nat.gcd_dvd_right d e
  apply hNA
  refine ⟨u,d,m/d+1,hdpos,Nat.succ_pos _,?_⟩
  intro z
  constructor
  · intro hz
    obtain ⟨huz,hzv⟩ := mem_Icc.mp (hsub hz)
    have hdiv := (hdv _ (hR z hz)).trans (Nat.gcd_dvd_right m (offsetMagnitude u z))
    have hoff : offsetMagnitude u z = z-u := by unfold offsetMagnitude; omega
    rw [hoff] at hdiv
    refine ⟨(z-u)/d, Nat.lt_succ_of_le (Nat.div_le_div_right (by dsimp [m]; omega)),?_⟩
    rw [Nat.div_mul_cancel hdiv]
    omega
  · rintro ⟨i,hi,rfl⟩
    have hid : i ≤ m/d := by omega
    have hmul : i*d ≤ m := (Nat.le_div_iff_mul_le hdpos).mp hid
    exact hr _ (mem_Icc.mpr ⟨by omega,by dsimp [m] at hmul; omega⟩)
      (by change d ∣ u+i*d-u; rw [Nat.add_sub_cancel_left]; exact dvd_mul_left _ _)

theorem fixed_pair_board_bound_of_incomparable_runs {n u v : ℕ} {U : Finset ℕ}
    {F S : Finset (Finset ℕ)} (hF : Admissible n F) (hSF : S ⊆ F)
    (huv : u < v) (hu : u ∈ U) (hv : v ∈ U)
    (hU : ∀ A ∈ S, A ⊆ U) (hpair : ∀ A ∈ S, u ∈ A ∧ v ∈ A)
    (hgap : ∀ A ∈ S, ¬ PairHasDefect A u v →
      ∃ d e : ℕ, d ∣ v-u ∧ e ∣ v-u ∧ positiveRun A u v d ∧ positiveRun A u v e ∧
        ¬ positiveRun A u v (d.gcd e)) :
    S.card ≤ U.card - 2 := by
  classical
  let D := S.filter (fun A => PairHasDefect A u v)
  let R := S \ D
  let Q := (U.erase u).erase v
  have hDS : D ⊆ S := filter_subset _ _
  have hRS : R ⊆ S := sdiff_subset
  obtain ⟨W,hW,hcard,hWR⟩ := pair_defect_reserve hF hSF hU hpair
  change W ⊆ Q at hW
  change W.card = D.card at hcard
  have hno A (hA : A ∈ R) : ¬ PairHasDefect A u v :=
    fun hd => (mem_sdiff.mp hA).2 (mem_filter.mpr ⟨hRS hA,hd⟩)
  have hr := incomparable_run_reserve hF (hRS.trans hSF) huv hWR
    (fun A hA => hpair A (hRS hA)) (fun A hA => no_hitting_of_no_pair_defect huv (hno A hA))
    (fun A hA => hgap A (hRS hA) (hno A hA))
  have hsub : (U \ W) ∩ Ioo u v ⊆ Q \ W := by
    intro z hz
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hz
    obtain ⟨hzU,hzW⟩ := mem_sdiff.mp h₁
    obtain ⟨hl,hr⟩ := mem_Ioo.mp h₂
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hr.ne,mem_erase.mpr ⟨hl.ne',hzU⟩⟩,hzW⟩
  have hR : R.card ≤ (Q \ W).card := hr.trans (card_le_card hsub)
  have hsplit : R.card + D.card = S.card := card_sdiff_add_card_eq_card hDS
  have hQsplit : (Q \ W).card + W.card = Q.card := card_sdiff_add_card_eq_card hW
  have hQ : Q.card = U.card - 2 := by
    dsimp [Q]
    rw [card_erase_of_mem (mem_erase.mpr ⟨huv.ne',hv⟩),card_erase_of_mem hu]
    omega
  omega

theorem fixed_pair_bracketed_board_bound {n u v : ℕ} {U : Finset ℕ}
    {F S : Finset (Finset ℕ)} (hF : Admissible n F) (hSF : S ⊆ F)
    (huv : u < v) (hu : u ∈ U) (hv : v ∈ U)
    (hU : ∀ A ∈ S, A ⊆ U) (hbracket : ∀ A ∈ S, A ⊆ Icc u v)
    (hpair : ∀ A ∈ S, u ∈ A ∧ v ∈ A) (hNA : ∀ A ∈ S, ¬ NonemptyAP A) :
    S.card ≤ U.card - 2 := by
  apply fixed_pair_board_bound_of_incomparable_runs hF hSF huv hu hv hU hpair
  intro A hA hno
  exact bracketed_crooked_has_incomparable_runs huv (hpair A hA).1 (hpair A hA).2
    (hbracket A hA) (hNA A hA) (no_hitting_of_no_pair_defect huv hno)

theorem right_exterior_witness_same_gcd_private {n u v d z w : ℕ}
    {F : Finset (Finset ℕ)} {A B : Finset ℕ} (hF : Admissible n F)
    (hA : A ∈ F) (hB : B ∈ F) (huv : u < v) (hvz : v < z) (hzw : z ≤ w)
    (huB : u ∈ B) (hvB : v ∈ B) (hwB : w ∈ B) (hdB : u+d ∈ B)
    (hnoB : ¬ hittingDefect B {v} u) (hdef : DefectiveTriple A u (u+d) z)
    (hgcd : (v-u).gcd (z-u) = (v-u).gcd (w-u)) : A = B := by
  have hvw := hvz.trans_le hzw
  have hh : tripleHull u v w ⊆ B := by
    intro hz hzHull
    by_contra hmiss
    exact hnoB ⟨u,v,w,⟨huv,hvw,huB,hvB,hwB,fun h => hmiss (h hzHull)⟩,
      by simp,v,by simp⟩
  have hzB : z ∈ B := by
    apply hh
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hzw⟩,?_⟩
    change (v-u).gcd (w-u) ∣ z-u
    rw [← hgcd]
    exact Nat.gcd_dvd_right _ _
  by_cases hn : A = B
  · exact hn
  · exact (defectiveTriple_private hF.1.1 hA hB hn hdef ⟨huB,hdB,hzB⟩).elim

theorem incomparable_exterior_collision_example :
    let A : Finset ℕ := {1,3,5,7,13}
    let B : Finset ℕ := {1,4,7,13}
    ¬ PairHasDefect A 1 7 ∧ ¬ PairHasDefect B 1 7 ∧
      DefectiveTriple A 1 3 13 ∧ DefectiveTriple B 1 4 13 ∧ NonemptyAP (A ∩ B) := by
  dsimp only
  have ha : ¬ PairHasDefect ({1,3,5,7,13} : Finset ℕ) 1 7 := by
    rintro ⟨w,h | h | h⟩
    · have := h.1
      have := h.2.2.1
      simp only [mem_insert,mem_singleton] at *
      omega
    · have h₁ := h.1
      have h₂ := h.2.1
      have hw := h.2.2.2.1
      simp only [mem_insert,mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> try omega
      · exact h.2.2.2.2.2 (by decide)
      · exact h.2.2.2.2.2 (by decide)
    · have h₂ := h.2.1
      have hw := h.2.2.2.2.1
      simp only [mem_insert,mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> try omega
      exact h.2.2.2.2.2 (by decide)
  have hb : ¬ PairHasDefect ({1,4,7,13} : Finset ℕ) 1 7 := by
    rintro ⟨w,h | h | h⟩
    · have := h.1
      have := h.2.2.1
      simp only [mem_insert,mem_singleton] at *
      omega
    · have h₁ := h.1
      have h₂ := h.2.1
      have hw := h.2.2.2.1
      simp only [mem_insert,mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> try omega
      exact h.2.2.2.2.2 (by decide)
    · have h₂ := h.2.1
      have hw := h.2.2.2.2.1
      simp only [mem_insert,mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> try omega
      exact h.2.2.2.2.2 (by decide)
  refine ⟨ha,hb,?_,?_,?_⟩
  · exact ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩
  have he : ({1,3,5,7,13} : Finset ℕ) ∩ {1,4,7,13} = {1,7,13} := by decide
  rw [he]
  refine ⟨1,6,3,by decide,by decide,?_⟩
  intro x
  simp only [mem_insert,mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨0,by decide,rfl⟩
    · exact ⟨1,by decide,rfl⟩
    · exact ⟨2,by decide,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    have he : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases he with rfl | rfl | rfl <;> decide

#print axioms incomparable_run_reserve
#print axioms fixed_pair_bracketed_board_bound
#print axioms fixed_pair_board_bound_of_incomparable_runs
#print axioms right_exterior_witness_same_gcd_private
#print axioms incomparable_exterior_collision_example

end Erdos272.Nonstarred.Cutoff820
