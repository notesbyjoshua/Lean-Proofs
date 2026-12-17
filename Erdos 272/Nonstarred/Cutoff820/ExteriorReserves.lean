import Nonstarred.Cutoff820.ExteriorWitnesses
import Mathlib.Data.Finset.Sum

namespace Erdos272.Nonstarred.Cutoff820

open Finset

def smallerPrimes (q : ℕ) : Finset ℕ := (Ico 2 q).filter Nat.Prime

def primeRunSlots (b : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  b.primeFactors.sigma smallerPrimes

private def reservedSides (free : Bool → Finset ℕ) (b : ℕ) : Finset Bool :=
  univ.filter (fun side => b ∉ free side)

private def exteriorSlots (free : Bool → Finset ℕ) (b : ℕ) : Finset (Bool × ℕ) :=
  reservedSides free b ×ˢ b.divisors.erase 1

private def runSlots (catalogue : ℕ → Finset (Σ _ : ℕ, ℕ)) (free : Bool → Finset ℕ) (b : ℕ) :
    Finset (Sum (Σ _ : ℕ, ℕ) (Bool × ℕ)) :=
  (catalogue b).disjSum (exteriorSlots free b)

def catalogueRunSlotCapacity (catalogue : ℕ → Finset (Σ _ : ℕ, ℕ))
    (free : Bool → Finset ℕ) (b : ℕ) : ℕ :=
  (catalogue b).card + (reservedSides free b).card*(b.divisors.card-1)

def sidedRunSlotCapacity (free : Bool → Finset ℕ) (b : ℕ) : ℕ :=
  catalogueRunSlotCapacity primeRunSlots free b

def runSlotCapacity (free : Finset ℕ) (b : ℕ) : ℕ :=
  (primeRunSlots b).card + if b ∈ free then 0 else 2*(b.divisors.card-1)

theorem catalogueRunSlotCapacity_eq (catalogue : ℕ → Finset (Σ _ : ℕ, ℕ))
    (free : Bool → Finset ℕ) (b : ℕ) :
    catalogueRunSlotCapacity catalogue free b = (catalogue b).card +
      ((if b ∈ free false then 0 else 1) + (if b ∈ free true then 0 else 1))*
        (b.divisors.card-1) := by
  have hu : (univ : Finset Bool) = {false,true} := by decide
  by_cases hl : b ∈ free true <;> by_cases hr : b ∈ free false <;>
    simp [catalogueRunSlotCapacity,reservedSides,hu,filter_insert,filter_singleton,hl,hr]

theorem sidedRunSlotCapacity_eq (free : Bool → Finset ℕ) (b : ℕ) :
    sidedRunSlotCapacity free b = (primeRunSlots b).card +
      ((if b ∈ free false then 0 else 1) + (if b ∈ free true then 0 else 1))*
        (b.divisors.card-1) :=
  catalogueRunSlotCapacity_eq primeRunSlots free b

private theorem runSlots_card {catalogue : ℕ → Finset (Σ _ : ℕ, ℕ)}
    {free : Bool → Finset ℕ} {b : ℕ} (hb : 0 < b) :
    (runSlots catalogue free b).card = catalogueRunSlotCapacity catalogue free b := by
  have h1 : 1 ∈ b.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,hb.ne'⟩
  simp [runSlots,catalogueRunSlotCapacity,exteriorSlots,card_erase_of_mem h1]

structure InteriorWitness (A : Finset ℕ) (u v d p q : ℕ) : Prop where
  step_pos : 0 < d
  step_dvd : d ∣ v-u
  run : positiveRun A u v d
  prime_p : p.Prime
  prime_q : q.Prime
  ordered : p < q
  small_prime_dvd : p ∣ d
  prime_dvd : q ∣ (v-u)/d
  triple : DefectiveTriple A u (u+d) (u+(d/p)*q)

private theorem nonclosed_interior_witness {A : Finset ℕ} {u v : ℕ}
    (huv : u < v) (hu : u ∈ A) (hv : v ∈ A) (hno : ¬ PairHasDefect A u v)
    (hfail : ¬ RunsGcdClosed A u v) : ∃ d p q, InteriorWitness A u v d p q := by
  unfold RunsGcdClosed at hfail
  push_neg at hfail
  obtain ⟨a,b,ha,hb,har,hbr,hab⟩ := hfail
  have hhit := no_hitting_of_no_pair_defect huv hno
  obtain ⟨g,p,q,hg,hp,hq,hlt,hprod,_,_,hdef⟩ :=
    prime_obstruction_supplies_private_witness hhit hu hv huv har hbr ha hb hab
  let d := g*p
  have hd : 0 < d := Nat.mul_pos hg hp.pos
  have hdm : d ∣ v-u := (dvd_mul_right d q).trans hprod
  obtain ⟨j,hj⟩ := hprod
  have hfac : v-u = d*(q*j) := by simpa only [d,Nat.mul_assoc] using hj
  have hquot : (v-u)/d = q*j := by rw [hfac,Nat.mul_div_cancel_left _ hd]
  have hgen := right_anchor_generated_run hhit hu hv huv hdef.2.2.2.1
  have hoff : offsetMagnitude u (u+g*p) = d := by
    rw [right_offset (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  rw [hoff,Nat.gcd_eq_right_iff_dvd.mpr hdm] at hgen
  refine ⟨d,p,q,hd,hdm,hgen,hp,hq,hlt,dvd_mul_left p g,⟨j,hquot⟩,?_⟩
  simpa only [d,Nat.mul_div_cancel _ hp.pos] using hdef

private def primitiveSites (u m d : ℕ) : Finset ℕ :=
  ((range (m/d)).filter (Nat.Coprime (m/d))).image (fun i => u+i*d)

private theorem primitiveSites_card {u m d : ℕ} (hd : 0 < d) :
    (primitiveSites u m d).card = (m/d).totient := by
  rw [primitiveSites,card_image_of_injective,Nat.totient_eq_card_coprime]
  intro i j h
  exact (Nat.mul_left_inj hd.ne').mp (Nat.add_left_cancel h)

private theorem primitiveSites_spec {u m d z : ℕ} (hd : 0 < d) (hdm : d ∣ m)
    (hb : 1 < m/d) (hz : z ∈ primitiveSites u m d) :
    u < z ∧ z < u+m ∧ d ∣ z-u ∧ m.gcd (z-u) = d := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  obtain ⟨hi,hcop⟩ := mem_filter.mp hi
  have hi' := mem_range.mp hi
  have hi0 : i ≠ 0 := by
    rintro rfl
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

private theorem quotient_dvd_reverses {m d e : ℕ}
    (hd : 0 < d) (hdm : d ∣ m) (hem : e ∣ m)
    (h : m/d ∣ m/e) (hm : 0 < m) : e ∣ d := by
  obtain ⟨k,hk⟩ := h
  have h₁ := Nat.div_mul_cancel hdm
  have h₂ : (m/d)*(k*e) = (m/d)*d := by
    calc
      _ = (m/e)*e := by rw [hk,Nat.mul_assoc]
      _ = m := Nat.div_mul_cancel hem
      _ = _ := h₁.symm
  have hpos : 0 < m/d := Nat.div_pos (Nat.le_of_dvd hm hdm) hd
  have he : k*e = d := (Nat.mul_right_inj hpos.ne').mp h₂
  exact ⟨k,by rw [← he,Nat.mul_comm]⟩

theorem fixed_pair_with_separate_run_reserves {n u v : ℕ} {U : Finset ℕ}
    {free : Bool → Finset ℕ} {special reserve : ℕ → Prop}
    [DecidablePred special] [DecidablePred reserve] {catalogue : ℕ → Finset (Σ _ : ℕ, ℕ)}
    {F S : Finset (Finset ℕ)} (hF : Admissible n F) (hSF : S ⊆ F)
    (huv : u < v) (hu : u ∈ U) (hv : v ∈ U)
    (hU : ∀ A ∈ S, A ⊆ U) (hpair : ∀ A ∈ S, u ∈ A ∧ v ∈ A)
    (hNA : ∀ A ∈ S, ¬ NonemptyAP A)
    (hchain : ∀ side b, b ∈ free side → ∀ c ∈ free side, b ∣ c ∨ c ∣ b)
    (hslot : ∀ d p q : ℕ, d ∣ v-u → p.Prime → q.Prime → p < q →
      p ∣ d → q ∣ (v-u)/d → 1 < (v-u)/d → (⟨q,p⟩ : Σ _ : ℕ, ℕ) ∈ catalogue ((v-u)/d))
    (hcapacity : ∀ d : ℕ, d ∣ v-u → 1 < (v-u)/d → ¬special d →
      catalogueRunSlotCapacity catalogue free ((v-u)/d) ≤ ((v-u)/d).totient)
    (hinterior : ∀ d z, ¬special d → (v-u).gcd (z-u) = d → ¬reserve z)
    (hexterior : ∀ A d z, ¬special d → ExteriorWitness A u v d z →
      (v-u)/d ∈ free (decide (z < u)) → ¬reserve z)
    (hspecial : ∀ (P : Finset (Finset ℕ)) (available : Finset ℕ) (d x y : Finset ℕ → ℕ),
      P ⊆ S → (∀ A ∈ P, ¬PairHasDefect A u v ∧ special (d A) ∧
        (RunsGcdClosed A u v → ExteriorWitness A u v (d A) (x A)) ∧
        (¬RunsGcdClosed A u v → InteriorWitness A u v (d A) (x A) (y A))) →
      (∀ A ∈ P, ∀ z ∈ A, z ≠ u → z ≠ v → z ∈ available) →
      P.card ≤ (available.filter reserve).card) :
    S.card ≤ U.card-2 := by
  classical
  let m := v-u
  have hm : 0 < m := by dsimp [m]; omega
  let D := S.filter (fun A => PairHasDefect A u v)
  let R := S \ D
  let Q := (U.erase u).erase v
  have hDS : D ⊆ S := filter_subset _ _
  have hRS : R ⊆ S := sdiff_subset
  obtain ⟨W,hW,hWcard,hWR⟩ := pair_defect_reserve hF hSF hU hpair
  change W ⊆ Q at hW
  change W.card = D.card at hWcard
  have hno A (hA : A ∈ R) : ¬ PairHasDefect A u v :=
    fun h => (mem_sdiff.mp hA).2 (mem_filter.mpr ⟨hRS hA,h⟩)
  have data A : ∃ d x y, A ∈ R →
      (if RunsGcdClosed A u v then ExteriorWitness A u v d x else InteriorWitness A u v d x y) := by
    by_cases hA : A ∈ R
    · obtain ⟨huA,hvA⟩ := hpair A (hRS hA)
      by_cases hc : RunsGcdClosed A u v
      · obtain ⟨d,z,he⟩ := gcd_closed_exterior_witness huv huA hvA (hNA A (hRS hA)) (hno A hA) hc
        exact ⟨d,z,0,fun _ => by simpa only [hc,if_true] using he⟩
      · obtain ⟨d,p,q,hi⟩ := nonclosed_interior_witness huv huA hvA (hno A hA) hc
        exact ⟨d,p,q,fun _ => by simpa only [hc,if_false] using hi⟩
    · exact ⟨0,0,0,fun h => (hA h).elim⟩
  choose d x y hy using data
  have hext A (hA : A ∈ R) (hc : RunsGcdClosed A u v) : ExteriorWitness A u v (d A) (x A) := by
    simpa only [hc,if_true] using hy A hA
  have hint A (hA : A ∈ R) (hc : ¬ RunsGcdClosed A u v) : InteriorWitness A u v (d A) (x A) (y A) := by
    simpa only [hc,if_false] using hy A hA
  let b A := m/d A
  let g A := m.gcd (offsetMagnitude u (x A))
  have hgdata A (hA : A ∈ R) (hc : RunsGcdClosed A u v) :
      g A/d A ∈ (b A).divisors.erase 1 := by
    have he := hext A hA hc
    have hdg : d A ∣ g A := Nat.dvd_gcd he.step_dvd he.offset_dvd
    have hgm : g A ∣ m := Nat.gcd_dvd_left _ _
    have hquot : g A/d A ∣ b A := by
      obtain ⟨j,hj⟩ := hgm
      change m = g A*j at hj
      have hfac : m = d A*((g A/d A)*j) := by
        calc
          _ = g A*j := hj
          _ = _ := by rw [← Nat.mul_assoc,Nat.mul_comm (d A) (g A/d A),Nat.div_mul_cancel hdg]
      refine ⟨j,?_⟩
      change m/d A = (g A/d A)*j
      rw [hfac,Nat.mul_div_cancel_left _ he.step_pos]
    have hpos : 0 < b A := Nat.div_pos (Nat.le_of_dvd hm he.step_dvd) he.step_pos
    have hq : 1 < g A/d A := by
      have := Nat.div_mul_cancel hdg
      apply lt_of_not_ge
      intro hle
      have hh := Nat.mul_le_mul_right (d A) hle
      have hlt := he.gcd_gt
      change d A < g A at hlt
      omega
    exact mem_erase.mpr ⟨hq.ne',Nat.mem_divisors.mpr ⟨hquot,hpos.ne'⟩⟩
  have hbase A (hA : A ∈ R) : 0 < d A ∧ d A ∣ m ∧ 1 < b A ∧ positiveRun A u v (d A) := by
    by_cases hc : RunsGcdClosed A u v
    · have h := hext A hA hc
      have hdiv := (Nat.mem_divisors.mp (mem_erase.mp (hgdata A hA hc)).2).1
      have hne := (mem_erase.mp (hgdata A hA hc)).1
      have hpos := (Nat.mem_divisors.mp (mem_erase.mp (hgdata A hA hc)).2).2
      have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hpos) hdiv
      have hpos' := Nat.pos_of_dvd_of_pos hdiv (Nat.pos_of_ne_zero hpos)
      exact ⟨h.step_pos,h.step_dvd,by omega,h.run⟩
    · have h := hint A hA hc
      have hpos := Nat.div_pos (Nat.le_of_dvd hm h.step_dvd) h.step_pos
      exact ⟨h.step_pos,h.step_dvd,h.prime_q.one_lt.trans_le (Nat.le_of_dvd hpos h.prime_dvd),h.run⟩
  let P := R.filter (fun A => special (d A))
  let R' := R \ P
  have hR' : R' ⊆ R := sdiff_subset
  have hordinary A (hA : A ∈ R') : ¬special (d A) :=
    fun h => (mem_sdiff.mp hA).2 (mem_filter.mpr ⟨hR' hA,h⟩)
  let V := (Q \ W).filter (fun z => ¬reserve z)
  have hspecialCount : P.card ≤ ((Q \ W).filter reserve).card := by
    refine hspecial P (Q \ W) d x y (fun _ h => hRS (mem_filter.mp h).1) ?_ ?_
    · intro A hA
      obtain ⟨hAR,hsp⟩ := mem_filter.mp hA
      exact ⟨hno A hAR,hsp,hext A hAR,hint A hAR⟩
    · intro A hA z hz hzu hzv
      obtain ⟨hzu',hzw⟩ := mem_sdiff.mp (hWR A (mem_filter.mp hA).1 hz)
      exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hzv,mem_erase.mpr ⟨hzu,hzu'⟩⟩,hzw⟩
  let T := R'.filter (fun A => RunsGcdClosed A u v ∧ b A ∈ free (decide (x A < u)))
  let K := R' \ T
  have hT : T ⊆ R' := filter_subset _ _
  have hK' : K ⊆ R' := sdiff_subset
  have hK : K ⊆ R := hK'.trans hR'
  let I := V ∩ Ioo u v
  have houtside : T.card ≤ (V \ I).card := by
    apply card_le_card_of_injOn x
    · intro A hA
      obtain ⟨hAR,hc,hfree⟩ := mem_filter.mp hA
      have he := hext A (hR' hAR) hc
      obtain ⟨hU,hW⟩ := mem_sdiff.mp (hWR A (hR' hAR) he.site_mem)
      have hne₁ : x A ≠ u := by rcases he.outside with h | h <;> omega
      have hne₂ : x A ≠ v := by rcases he.outside with h | h <;> omega
      refine mem_sdiff.mpr ⟨mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne₂,mem_erase.mpr ⟨hne₁,hU⟩⟩,hW⟩,
          hexterior _ _ _ (hordinary _ hAR) he hfree⟩,?_⟩
      intro hI
      obtain ⟨hl,hh⟩ := mem_Ioo.mp (mem_inter.mp hI).2
      rcases he.outside with h | h <;> omega
    · intro A hA B hB he
      obtain ⟨hAR,hAc,hAf⟩ := mem_filter.mp hA
      obtain ⟨hBR,hBc,hBf⟩ := mem_filter.mp hB
      have hza := hext A (hR' hAR) hAc
      have hzb := hext B (hR' hBR) hBc
      change x A = x B at he
      rw [← he] at hzb
      apply Classical.byContradiction
      intro hne
      have hnc := exterior_witness_collision_incomparable hF (hSF (hRS (hR' hAR))) (hSF (hRS (hR' hBR)))
        huv (hpair A (hRS (hR' hAR))).1 (hpair B (hRS (hR' hBR))).1 hza hzb hne
      have hBf' : b B ∈ free (decide (x A < u)) := by rwa [he]
      rcases hchain _ _ hAf _ hBf' with ha | hb
      · exact hnc.2 (quotient_dvd_reverses hza.step_pos hza.step_dvd hzb.step_dvd ha hm)
      · exact hnc.1 (quotient_dvd_reverses hzb.step_pos hzb.step_dvd hza.step_dvd hb hm)
  let J := K.image d
  let slot A : Sum (Σ _ : ℕ, ℕ) (Bool × ℕ) :=
    if RunsGcdClosed A u v then Sum.inr (decide (x A < u),g A/d A)
    else Sum.inl ⟨y A,x A⟩
  have hcount : K.card ≤ (J.sigma (fun i => runSlots catalogue free (m/i))).card := by
    apply card_le_card_of_injOn (fun A => (⟨d A,slot A⟩ : Σ _ : ℕ, Sum (Σ _ : ℕ, ℕ) (Bool × ℕ)))
    · intro A hA
      have hAR := hK hA
      refine mem_sigma.mpr ⟨mem_image_of_mem _ hA,?_⟩
      change slot A ∈ runSlots catalogue free (b A)
      by_cases hc : RunsGcdClosed A u v
      · have hf : b A ∉ free (decide (x A < u)) :=
          fun h => (mem_sdiff.mp hA).2 (mem_filter.mpr ⟨hK' hA,hc,h⟩)
        simp only [slot,hc,if_true,runSlots,inr_mem_disjSum,exteriorSlots,mem_product]
        exact ⟨mem_filter.mpr ⟨mem_univ _,hf⟩,hgdata A hAR hc⟩
      · have h := hint A hAR hc
        have hpos : 1 < b A := (hbase A hAR).2.2.1
        simp only [slot,hc,if_false,runSlots,inl_mem_disjSum]
        exact hslot _ _ _ h.step_dvd h.prime_p h.prime_q h.ordered h.small_prime_dvd h.prime_dvd hpos
    · intro A hA B hB he
      have hd : d A = d B := congrArg Sigma.fst he
      have hs : slot A = slot B :=
        congrArg (fun p : Σ _ : ℕ, Sum (Σ _ : ℕ, ℕ) (Bool × ℕ) => p.2) he
      have hAR := hK hA
      have hBR := hK hB
      by_cases ha : RunsGcdClosed A u v <;> by_cases hb : RunsGcdClosed B u v
      · have hza := hext A hAR ha
        have hzb := hext B hBR hb
        have hga : d A ∣ g A := Nat.dvd_gcd hza.step_dvd hza.offset_dvd
        have hgb : d B ∣ g B := Nat.dvd_gcd hzb.step_dvd hzb.offset_dvd
        have hs' := Sum.inr.inj (by simpa only [slot,ha,hb,if_true] using hs)
        have hside : x A < u ↔ x B < u := by
          simpa only [decide_eq_decide] using congrArg Prod.fst hs'
        have hquot := congrArg Prod.snd hs'
        have hgcd : g A = g B := by
          change g A/d A = g B/d B at hquot
          have he : (g A/d A)*d A = (g B/d B)*d B := congrArg₂ (·*·) hquot hd
          rwa [Nat.div_mul_cancel hga, Nat.div_mul_cancel hgb] at he
        rw [← hd] at hzb
        exact same_side_same_gcd_exterior_private hF (hSF (hRS hAR)) (hSF (hRS hBR)) huv
          (hpair A (hRS hAR)).1 (hpair A (hRS hAR)).2 (hpair B (hRS hBR)).1
          (hpair B (hRS hBR)).2 (hno A hAR) (hno B hBR) hza hzb hside hgcd
      · simp [slot,ha,hb] at hs
      · simp [slot,ha,hb] at hs
      · have hza := (hint A hAR ha).triple
        have hzb := (hint B hBR hb).triple
        have hs' : (⟨y A,x A⟩ : Σ _ : ℕ, ℕ) = ⟨y B,x B⟩ :=
          Sum.inl.inj (by simpa only [slot,ha,hb,if_false] using hs)
        have hp : x A = x B := congrArg (fun x : Σ _ : ℕ, ℕ => x.2) hs'
        have hq : y A = y B := congrArg Sigma.fst hs'
        rw [← hd,← hp,← hq] at hzb
        by_cases hne : A = B
        · exact hne
        · exact (defectiveTriple_private hF.1.1 (hSF (hRS hAR)) (hSF (hRS hBR)) hne hza
            ⟨hzb.2.2.1,hzb.2.2.2.1,hzb.2.2.2.2.1⟩).elim
  have hbudget : (J.sigma (fun i => runSlots catalogue free (m/i))).card ≤
      (J.sigma (primitiveSites u m)).card := by
    rw [card_sigma,card_sigma]
    apply sum_le_sum
    intro i hi
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hi
    obtain ⟨hp,hd,hb,_⟩ := hbase A (hK hA)
    have hpos : 0 < m/d A := by change 0 < b A; omega
    rw [runSlots_card hpos,primitiveSites_card hp]
    exact hcapacity _ hd hb (hordinary _ (hK' hA))
  have hIcount : (J.sigma (primitiveSites u m)).card ≤ I.card := by
    apply card_le_card_of_injOn (fun a : Σ _ : ℕ, ℕ => a.2)
    · rintro ⟨i,z⟩ hm
      obtain ⟨hi,hz⟩ := mem_sigma.mp hm
      obtain ⟨A,hA,he⟩ := mem_image.mp hi
      change d A = i at he
      subst i
      obtain ⟨hp,hd,hb,hr⟩ := hbase A (hK hA)
      obtain ⟨hl,hu,hdiv,hgcd⟩ := primitiveSites_spec hp hd hb hz
      have hu' : z < v := by dsimp [m] at hu; omega
      obtain ⟨hzU,hzW⟩ := mem_sdiff.mp
        (hWR A (hK hA) (hr z (mem_Icc.mpr ⟨hl.le,hu'.le⟩) hdiv))
      exact mem_inter.mpr ⟨mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hu'.ne,mem_erase.mpr ⟨hl.ne',hzU⟩⟩,hzW⟩,
          hinterior _ _ (hordinary _ (hK' hA)) hgcd⟩,mem_Ioo.mpr ⟨hl,hu'⟩⟩
    · rintro ⟨i,z⟩ h₁ ⟨j,w⟩ h₂ he
      change z = w at he
      subst w
      obtain ⟨hi,hz⟩ := mem_sigma.mp h₁
      obtain ⟨hj,hw⟩ := mem_sigma.mp h₂
      obtain ⟨A,hA,hi⟩ := mem_image.mp hi
      obtain ⟨B,hB,hj⟩ := mem_image.mp hj
      change d A = i at hi
      change d B = j at hj
      subst i
      subst j
      obtain ⟨ha,ham,hab,_⟩ := hbase A (hK hA)
      obtain ⟨hd,hdm,hdb,_⟩ := hbase B (hK hB)
      have he' := (primitiveSites_spec ha ham hab hz).2.2.2.symm.trans
        (primitiveSites_spec hd hdm hdb hw).2.2.2
      rw [he']
  have hI : I ⊆ V := inter_subset_left
  have hinner := hcount.trans (hbudget.trans hIcount)
  have hsplit : K.card + T.card = R'.card := card_sdiff_add_card_eq_card hT
  have hsplit' : (V \ I).card + I.card = V.card := card_sdiff_add_card_eq_card hI
  have hPC : R'.card + P.card = R.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have hVC : ((Q \ W).filter reserve).card + V.card = (Q \ W).card :=
    filter_card_add_filter_neg_card_eq_card reserve
  have hDsplit : R.card + D.card = S.card := card_sdiff_add_card_eq_card hDS
  have hWsplit : (Q \ W).card + W.card = Q.card := card_sdiff_add_card_eq_card hW
  have hQcard : Q.card = U.card - 2 := by
    dsimp [Q]
    rw [card_erase_of_mem (mem_erase.mpr ⟨huv.ne',hv⟩),card_erase_of_mem hu]
    omega
  omega

theorem fixed_pair_from_catalogue_run_reserve_capacity {n u v : ℕ} {U : Finset ℕ}
    {free : Bool → Finset ℕ} {catalogue : ℕ → Finset (Σ _ : ℕ, ℕ)}
    {F S : Finset (Finset ℕ)} (hF : Admissible n F) (hSF : S ⊆ F)
    (huv : u < v) (hu : u ∈ U) (hv : v ∈ U)
    (hU : ∀ A ∈ S, A ⊆ U) (hpair : ∀ A ∈ S, u ∈ A ∧ v ∈ A)
    (hNA : ∀ A ∈ S, ¬ NonemptyAP A)
    (hchain : ∀ side b, b ∈ free side → ∀ c ∈ free side, b ∣ c ∨ c ∣ b)
    (hslot : ∀ d p q : ℕ, d ∣ v-u → p.Prime → q.Prime → p < q →
      p ∣ d → q ∣ (v-u)/d → 1 < (v-u)/d → (⟨q,p⟩ : Σ _ : ℕ, ℕ) ∈ catalogue ((v-u)/d))
    (hcapacity : ∀ b : ℕ, b ∣ v-u → 1 < b → catalogueRunSlotCapacity catalogue free b ≤ b.totient) :
    S.card ≤ U.card-2 := by
  refine fixed_pair_with_separate_run_reserves (special := fun _ => False)
    (reserve := fun _ => False) hF hSF huv hu hv hU hpair hNA hchain hslot ?_ ?_ ?_ ?_
  · intro d hd hb _
    exact hcapacity _ (Nat.div_dvd_of_dvd hd) hb
  · simp
  · simp
  · intro P available d x y _ h _
    have he : P = ∅ := not_nonempty_iff_eq_empty.mp
      (fun ⟨A,hA⟩ => (h A hA).2.1)
    simp [he]

theorem fixed_pair_from_sided_run_reserve_capacity {n u v : ℕ} {U : Finset ℕ}
    {free : Bool → Finset ℕ}
    {F S : Finset (Finset ℕ)} (hF : Admissible n F) (hSF : S ⊆ F)
    (huv : u < v) (hu : u ∈ U) (hv : v ∈ U)
    (hU : ∀ A ∈ S, A ⊆ U) (hpair : ∀ A ∈ S, u ∈ A ∧ v ∈ A)
    (hNA : ∀ A ∈ S, ¬ NonemptyAP A)
    (hchain : ∀ side b, b ∈ free side → ∀ c ∈ free side, b ∣ c ∨ c ∣ b)
    (hcapacity : ∀ b : ℕ, b ∣ v-u → 1 < b → sidedRunSlotCapacity free b ≤ b.totient) :
    S.card ≤ U.card-2 := by
  refine fixed_pair_from_catalogue_run_reserve_capacity (catalogue := primeRunSlots)
    hF hSF huv hu hv hU hpair hNA hchain ?_ hcapacity
  intro d p q _ hp hq hlt _ hqdiv hpos
  exact mem_sigma.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,hqdiv,by omega⟩,
    mem_filter.mpr ⟨mem_Ico.mpr ⟨hp.two_le,hlt⟩,hp⟩⟩

theorem fixed_pair_from_run_reserve_capacity {n u v : ℕ} {U free : Finset ℕ}
    {F S : Finset (Finset ℕ)} (hF : Admissible n F) (hSF : S ⊆ F)
    (huv : u < v) (hu : u ∈ U) (hv : v ∈ U)
    (hU : ∀ A ∈ S, A ⊆ U) (hpair : ∀ A ∈ S, u ∈ A ∧ v ∈ A)
    (hNA : ∀ A ∈ S, ¬ NonemptyAP A)
    (hchain : ∀ b ∈ free, ∀ c ∈ free, b ∣ c ∨ c ∣ b)
    (hcapacity : ∀ b : ℕ, b ∣ v-u → 1 < b → runSlotCapacity free b ≤ b.totient) :
    S.card ≤ U.card-2 := by
  refine fixed_pair_from_sided_run_reserve_capacity (free := fun _ => free) hF hSF
    huv hu hv hU hpair hNA (fun _ => hchain) ?_
  intro b hd hb
  have he : sidedRunSlotCapacity (fun _ => free) b = runSlotCapacity free b := by
    rw [sidedRunSlotCapacity_eq,runSlotCapacity]
    by_cases h : b ∈ free <;> simp [h]
  rw [he]
  exact hcapacity b hd hb

#print axioms fixed_pair_with_separate_run_reserves
#print axioms fixed_pair_from_catalogue_run_reserve_capacity
#print axioms fixed_pair_from_sided_run_reserve_capacity
#print axioms fixed_pair_from_run_reserve_capacity

end Erdos272.Nonstarred.Cutoff820
