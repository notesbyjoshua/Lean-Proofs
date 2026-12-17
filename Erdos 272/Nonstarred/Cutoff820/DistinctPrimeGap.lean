import Nonstarred.Cutoff820.ExteriorWitnesses

namespace Erdos272.Nonstarred.Cutoff820

open Finset

private theorem dvd_distinct_prime_product {p q d : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hd : d ∣ p*q) :
    d = 1 ∨ d = p ∨ d = q ∨ d = p*q := by
  obtain ⟨a,b,ha,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  rcases (Nat.dvd_prime hp).mp ha with rfl | rfl <;>
    rcases (Nat.dvd_prime hq).mp hb with rfl | rfl <;> simp

private theorem incomparable_distinct_prime_steps {p q d e : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hd : d ∣ p*q) (he : e ∣ p*q)
    (hne : ¬ d ∣ e ∧ ¬ e ∣ d) : (d = p ∧ e = q) ∨ (d = q ∧ e = p) := by
  have hx {a b : ℕ} (ha : a ∣ p*q) (hb : b ∣ p*q) (h : ¬ a ∣ b ∧ ¬ b ∣ a) :
      a = p ∨ a = q := by
    rcases dvd_distinct_prime_product hp hq ha with rfl | rfl | rfl | rfl
    · exact (h.1 (one_dvd _)).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (h.2 hb).elim
  rcases hx hd he hne with rfl | rfl <;>
    rcases hx he hd ⟨hne.2,hne.1⟩ with rfl | rfl
  · exact (hne.1 (dvd_refl _)).elim
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩
  · exact (hne.1 (dvd_refl _)).elim

private theorem nonclosed_distinct_prime_defect {A : Finset ℕ} {u v p q : ℕ}
    (huv : u < v) (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hm : v-u = p*q)
    (hu : u ∈ A) (hv : v ∈ A) (hno : ¬ PairHasDefect A u v)
    (hfail : ¬ RunsGcdClosed A u v) : DefectiveTriple A u (u+p) (u+q) := by
  unfold RunsGcdClosed at hfail
  push_neg at hfail
  obtain ⟨d,e,hd,he,hdr,her,hbad⟩ := hfail
  have hinc : ¬ d ∣ e ∧ ¬ e ∣ d := by
    constructor
    · intro h
      exact hbad ((Nat.gcd_eq_left_iff_dvd.mpr h).symm ▸ hdr)
    · intro h
      exact hbad ((Nat.gcd_eq_right_iff_dvd.mpr h).symm ▸ her)
  have hmP : p ∣ v-u := hm ▸ dvd_mul_right p q
  have hmQ : q ∣ v-u := hm ▸ dvd_mul_left q p
  have hcop := (Nat.coprime_primes hp hq).2 hpq.ne
  have hdiv := incomparable_distinct_prime_steps hp hq (hm ▸ hd) (hm ▸ he) hinc
  have hruns : positiveRun A u v p ∧ positiveRun A u v q ∧ ¬ positiveRun A u v 1 := by
    rcases hdiv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨hdr,her,fun h => hbad (hcop.gcd_eq_one.symm ▸ h)⟩
    · exact ⟨her,hdr,fun h => hbad (by rwa [hcop.symm.gcd_eq_one])⟩
  have hpv := Nat.le_of_dvd (show 0 < v-u by omega) hmP
  have hqv := Nat.le_of_dvd (show 0 < v-u by omega) hmQ
  have hupA : u+p ∈ A := hruns.1 _ (mem_Icc.mpr ⟨by omega,by omega⟩) (by simp)
  have huqA : u+q ∈ A := hruns.2.1 _ (mem_Icc.mpr ⟨by omega,by omega⟩) (by simp)
  have hmiss := absent_positive_run_missing_first (no_hitting_of_no_pair_defect huv hno) hu hv
    (d := 1) (by decide) huv (one_dvd _) hruns.2.2
  refine ⟨by have := hp.pos; omega,by omega,hu,hupA,huqA,fun hs => hmiss (hs ?_)⟩
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by have := hq.pos; omega⟩,?_⟩
  change (u+p-u).gcd (u+q-u) ∣ u+1-u
  rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,hcop.gcd_eq_one]
  exact one_dvd _

theorem fixed_pair_distinct_prime_gap_board_bound {n u v p q : ℕ} {U : Finset ℕ}
    {F S : Finset (Finset ℕ)} (hF : Admissible n F) (hSF : S ⊆ F)
    (huv : u < v) (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hm : v-u = p*q)
    (hu : u ∈ U) (hv : v ∈ U)
    (hU : ∀ A ∈ S, A ⊆ U) (hpair : ∀ A ∈ S, u ∈ A ∧ v ∈ A)
    (hNA : ∀ A ∈ S, ¬ NonemptyAP A) :
    S.card ≤ U.card - 2 := by
  classical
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
  have hinside A (hA : A ∈ R) (h : ¬ RunsGcdClosed A u v) :
      DefectiveTriple A u (u+p) (u+q) :=
    nonclosed_distinct_prime_defect huv hp hq hpq hm (hpair A (hRS hA)).1
      (hpair A (hRS hA)).2 (hno A hA) h
  have data A : ∃ d z, A ∈ R → RunsGcdClosed A u v → ExteriorWitness A u v d z := by
    by_cases he : A ∈ R ∧ RunsGcdClosed A u v
    · obtain ⟨d,z,h⟩ := gcd_closed_exterior_witness huv (hpair A (hRS he.1)).1
        (hpair A (hRS he.1)).2 (hNA A (hRS he.1)) (hno A he.1) he.2
      exact ⟨d,z,fun _ _ => h⟩
    · exact ⟨0,0,fun hA h => (he ⟨hA,h⟩).elim⟩
  choose d z hz using data
  let moved A := d A = p ∧ (v-u).gcd (offsetMagnitude u (z A)) = v-u
  let f A := if RunsGcdClosed A u v then
    (if moved A then (if z A < u then u+p else u+2*p) else z A)
    else u+q
  have hp2 := hp.two_le
  have hq3 : 3 ≤ q := by omega
  have h2mul : 2*p < p*q := by
    rw [Nat.mul_comm p q]
    exact Nat.mul_lt_mul_of_pos_right (show 2 < q by omega) hp.pos
  have hqmul : q < p*q := by
    have h := Nat.mul_le_mul_right q hp2
    omega
  have hpv : u+p < v := by omega
  have hqv : u+q < v := by omega
  have h2pv : u+2*p < v := by omega
  have hpqsite : u+p ≠ u+q := by omega
  have h2pq : u+2*p ≠ u+q := by
    intro he
    have hpeq : q = 2*p := by omega
    have hpDVD : p ∣ q := hpeq ▸ dvd_mul_left p 2
    exact hpq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hpDVD)
  have hmove_mem A (hA : A ∈ R) (hc : RunsGcdClosed A u v) (he : moved A) :
      u+p ∈ A ∧ u+2*p ∈ A := by
    have hr := (hz A hA hc).run
    change d A = p ∧ _ at he
    rw [he.1] at hr
    exact ⟨hr _ (mem_Icc.mpr ⟨by omega,hpv.le⟩) (by simp),
      hr _ (mem_Icc.mpr ⟨by omega,h2pv.le⟩) (by simp)⟩
  have hmem A (hA : A ∈ R) : f A ∈ A ∧ f A ≠ u ∧ f A ≠ v := by
    by_cases hc : RunsGcdClosed A u v
    · by_cases he : moved A
      · obtain ⟨h₁,h₂⟩ := hmove_mem A hA hc he
        by_cases hlt : z A < u
        · simp only [f,hc,he,hlt,if_true]
          exact ⟨h₁,by omega,hpv.ne⟩
        · simp only [f,hc,he,hlt,if_true,if_false]
          exact ⟨h₂,by omega,h2pv.ne⟩
      · simp only [f,hc,he,if_true,if_false]
        have hw := hz A hA hc
        exact ⟨hw.site_mem,by rcases hw.outside with h | h <;> omega,
          by rcases hw.outside with h | h <;> omega⟩
    · simp only [f,hc,if_false]
      exact ⟨(hinside A hA hc).2.2.2.2.1,by omega,hqv.ne⟩
  have hinj : Set.InjOn f (↑R : Set (Finset ℕ)) := by
    intro A hA B hB he
    change A ∈ R at hA
    change B ∈ R at hB
    by_cases hcA : RunsGcdClosed A u v <;> by_cases hcB : RunsGcdClosed B u v
    · have hza := hz A hA hcA
      have hzb := hz B hB hcB
      by_cases hmA : moved A <;> by_cases hmB : moved B
      · have hside : z A < u ↔ z B < u := by
          by_cases hlA : z A < u <;> by_cases hlB : z B < u
          all_goals simp only [f,hcA,hcB,hmA,hmB,hlA,hlB,if_true,if_false] at he
          all_goals omega
        have ha : d A = p := hmA.1
        have hb : d B = p := hmB.1
        rw [ha] at hza
        rw [hb] at hzb
        exact same_side_same_gcd_exterior_private hF (hSF (hRS hA)) (hSF (hRS hB)) huv
          (hpair A (hRS hA)).1 (hpair A (hRS hA)).2 (hpair B (hRS hB)).1 (hpair B (hRS hB)).2
          (hno A hA) (hno B hB) hza hzb hside (hmA.2.trans hmB.2.symm)
      · simp only [f,hcA,hcB,hmA,hmB,if_true,if_false] at he
        rcases hzb.outside with hlB | hrB <;> split at he <;> omega
      · simp only [f,hcA,hcB,hmA,hmB,if_true,if_false] at he
        rcases hza.outside with hlA | hrA <;> split at he <;> omega
      · have hzw : z A = z B := by simpa only [f,hcA,hcB,hmA,hmB,if_true,if_false] using he
        rw [← hzw] at hzb
        apply Classical.byContradiction
        intro hne
        have hinc := exterior_witness_collision_incomparable hF (hSF (hRS hA)) (hSF (hRS hB))
          huv (hpair A (hRS hA)).1 (hpair B (hRS hB)).1 hza hzb hne
        rcases incomparable_distinct_prime_steps hp hq (hm ▸ hza.step_dvd) (hm ▸ hzb.step_dvd) hinc with
          ⟨hdA,hdB⟩ | ⟨hdA,hdB⟩
        · have hprod : p*q ∣ offsetMagnitude u (z A) :=
            ((Nat.coprime_primes hp hq).2 hpq.ne).mul_dvd_of_dvd_of_dvd
              (hdA ▸ hza.offset_dvd) (hdB ▸ hzb.offset_dvd)
          exact hmA ⟨hdA,Nat.gcd_eq_left_iff_dvd.mpr (hm.symm ▸ hprod)⟩
        · have hprod : p*q ∣ offsetMagnitude u (z A) :=
            ((Nat.coprime_primes hp hq).2 hpq.ne).mul_dvd_of_dvd_of_dvd
              (hdB ▸ hzb.offset_dvd) (hdA ▸ hza.offset_dvd)
          exact hmB ⟨hdB,by rw [← hzw]; exact Nat.gcd_eq_left_iff_dvd.mpr (hm.symm ▸ hprod)⟩
    · by_cases hmA : moved A
      · simp only [f,hcA,hcB,hmA,if_true,if_false] at he
        split at he
        · exact (hpqsite he).elim
        · exact (h2pq he).elim
      · simp only [f,hcA,hcB,hmA,if_true,if_false] at he
        rcases (hz A hA hcA).outside with h | h <;> omega
    · by_cases hmB : moved B
      · simp only [f,hcA,hcB,hmB,if_true,if_false] at he
        split at he
        · exact (hpqsite he.symm).elim
        · exact (h2pq he.symm).elim
      · simp only [f,hcA,hcB,hmB,if_true,if_false] at he
        rcases (hz B hB hcB).outside with h | h <;> omega
    · by_cases hne : A = B
      · exact hne
      · have h := hinside B hB hcB
        exact (defectiveTriple_private hF.1.1 (hSF (hRS hA)) (hSF (hRS hB)) hne
          (hinside A hA hcA) ⟨h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩).elim
  have hcount : R.card ≤ (Q \ W).card := by
    apply card_le_card_of_injOn f _ hinj
    intro A hA
    obtain ⟨hf,hn₁,hn₂⟩ := hmem A hA
    obtain ⟨hfU,hfW⟩ := mem_sdiff.mp (hWR A hA hf)
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hn₂,mem_erase.mpr ⟨hn₁,hfU⟩⟩,hfW⟩
  have hsplit : R.card + D.card = S.card := card_sdiff_add_card_eq_card hDS
  have hQsplit : (Q \ W).card + W.card = Q.card := card_sdiff_add_card_eq_card hW
  have hQcard : Q.card = U.card - 2 := by
    dsimp [Q]
    rw [card_erase_of_mem (mem_erase.mpr ⟨huv.ne',hv⟩),card_erase_of_mem hu]
    omega
  omega

#print axioms fixed_pair_distinct_prime_gap_board_bound

end Erdos272.Nonstarred.Cutoff820
