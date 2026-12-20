import Nonstarred.Cutoff820.AllOrders.FamilyPrices

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

variable {u v n d : ℕ} {A U : Finset ℕ} {F S : Finset (Finset ℕ)}

/-- The finest complete run between the two anchors. -/
def Finest (A : Finset ℕ) (u v d : ℕ) :=
  d ∣ v-u ∧ positiveRun A u v d ∧ ∀ e, e ∣ v-u → positiveRun A u v e → d ≤ e

private theorem finest_exists (huv : u < v) (hu : u ∈ A) (hv : v ∈ A) :
    ∃ d, Finest A u v d := by
  let D := (range (v-u+1)).filter fun e => e ∣ v-u ∧ positiveRun A u v e
  have hD : D.Nonempty := by
    refine ⟨v-u,mem_filter.mpr ⟨mem_range.mpr (by omega),dvd_refl _,?_⟩⟩
    intro x hx he
    obtain ⟨hl,hr⟩ := mem_Icc.mp hx
    rcases eq_or_lt_of_le hl with h|h
    · exact h ▸ hu
    have := Nat.le_of_dvd (show 0 < x-u by omega) he
    rwa [show x = v by omega]
  refine ⟨D.min' hD,?_⟩
  obtain ⟨_,hd,hr⟩ := mem_filter.mp (min'_mem D hD)
  exact ⟨hd,hr,fun e he he' => min'_le D e (mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) he)),he,he'⟩)⟩

private theorem pair_base (huv : u < v) : Base {u,v} u v (v-u) := by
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

/-- If every other finest step divides d, all sites shared with the
other rows belong to a single progression inside A. -/
theorem finest_shared (hF : Admissible n F) (hs : S ⊆ F) (huv : u < v)
    (hp : ∀ B ∈ S, u ∈ B ∧ v ∈ B) (ha : A ∈ S) (hd : Finest A u v d)
    (hr : ∀ B ∈ S, positiveRun B u v d) :
    ∃ P ⊆ A, NonemptyAP P ∧ u ∈ P ∧ v ∈ P ∧ ∀ B ∈ S, B ≠ A → A ∩ B ⊆ P := by
  let P := A.filter (Track A u v (v-u) d)
  have hb (B) (h : B ∈ S) : ({u,v} : Finset ℕ) ⊆ B := by
    simp [insert_subset_iff,(hp B h).1,(hp B h).2]
  have sub : P ⊆ A := filter_subset _ _
  have hpos := Nat.pos_of_dvd_of_pos hd.1 (show 0 < v-u by omega)
  have run (x) (hl : u ≤ x) (hh : x ≤ v) (hm : u ≡ x [MOD d]) : x ∈ A :=
    hd.2.1 x (mem_Icc.mpr ⟨hl,hh⟩) ((Nat.modEq_iff_dvd' hl).mp hm)
  have hu : u ∈ P := mem_filter.mpr ⟨(hp A ha).1,hd.1,Nat.ModEq.refl _,
    fun x hl hh hm => run x (by omega) (by omega) hm⟩
  have hv : v ∈ P := mem_filter.mpr ⟨(hp A ha).2,hd.1,(Nat.modEq_iff_dvd' huv.le).mpr hd.1,
    fun x hl hh hm => run x (by omega) (by omega) hm⟩
  refine ⟨P,sub,full_track_ap (m := v-u) hpos huv.le hu ?_,hu,hv,?_⟩
  · intro z hz
    have ht := (mem_filter.mp hz).2
    refine ⟨hd.1,ht.residue,?_⟩
    intro x hl hh hm
    exact mem_filter.mpr ⟨ht.fill x hl hh hm,hd.1,hm,
      fun y hy hy' hmy => ht.fill y (by omega) (by omega) hmy⟩
  · intro B h hne z hz
    obtain ⟨hz,hz'⟩ := mem_inter.mp hz
    obtain ⟨e,ht,he⟩ := common_track (pair_base huv) (hb A ha) (hb B h)
      (hF.1.1.2 A (hs ha) B (hs h) hne.symm) hz hz'
    have hle := hd.2.2 e ht.dvd ht.run
    have h1 := Nat.le_of_dvd (show 0 < v-u by omega) hd.1
    have hi : u+d ∈ Icc u v := mem_Icc.mpr ⟨by omega,by omega⟩
    have h2 : d ∣ u+d-u := by simp
    have h3 := Nat.le_of_dvd hpos (he d (hd.2.1 _ hi h2) (hr B h _ hi h2))
    exact mem_filter.mpr ⟨hz,(show e = d by omega) ▸ ht⟩

/-- A chain of finest steps pays the full, unclipped deletion cost.
No crookedness, interval-board or lower order assumption is required. -/
theorem chain_deficit (hF : Admissible n F) (hs : S ⊆ F) (huv : u < v)
    (hp : ∀ A ∈ S, u ∈ A ∧ v ∈ A) (hb : ∀ A ∈ S, A ⊆ U)
    (hc : ∀ A ∈ S, ∀ B ∈ S, ∀ d e, Finest A u v d → Finest B u v e → d ∣ e ∨ e ∣ d) :
    ∑ A ∈ S, deficit A ≤ U.card-2 := by
  induction S using Finset.strongInductionOn generalizing U with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|hne
    · simp [he]
    have ex (A) : ∃ d, A ∈ S → Finest A u v d := by
      by_cases ha : A ∈ S
      · obtain ⟨d,hd⟩ := finest_exists huv (hp A ha).1 (hp A ha).2
        exact ⟨d,fun _ => hd⟩
      exact ⟨0,fun h => (ha h).elim⟩
    choose f hf using ex
    obtain ⟨A,ha,hmax⟩ := exists_max_image S f hne
    have hr (B) (h : B ∈ S) : positiveRun B u v (f A) := by
      apply positiveRun_upward (hf B h).2.1
      rcases hc B h A ha _ _ (hf B h) (hf A ha) with h'|h'
      · exact h'
      have he := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (hf B h).1 (by omega)) h'
      rw [Nat.le_antisymm (hmax B h) he]
    obtain ⟨P,hpA,hAP,hu,hv,hshared⟩ := finest_shared hF hs huv hp ha (hf A ha) hr
    let D := A \ P
    have hd : D ⊆ U := sdiff_subset.trans (hb A ha)
    have hU : ∀ B ∈ S.erase A, B ⊆ U \ D := by
      intro B h z hz
      obtain ⟨hne',h⟩ := mem_erase.mp h
      exact mem_sdiff.mpr ⟨hb B h hz,fun hm => (mem_sdiff.mp hm).2
        (hshared B h hne' (mem_inter.mpr ⟨(mem_sdiff.mp hm).1,hz⟩))⟩
    have sub := erase_subset A S
    have hi := ih (S.erase A) (erase_ssubset ha) (sub.trans hs)
      (fun B h => hp B (sub h)) hU (fun B h C k => hc B (sub h) C (sub k))
    have h2 : 2 ≤ (U \ D).card := by
      apply (card_pair huv.ne).ge.trans
      apply card_le_card
      intro z hz
      have hz' : z ∈ P := (show ({u,v} : Finset ℕ) ⊆ P by simp [insert_subset_iff,hu,hv]) hz
      exact mem_sdiff.mpr ⟨hb A ha (hpA hz'),fun h => (mem_sdiff.mp h).2 hz'⟩
    have hfee : deficit A ≤ D.card := by
      have hl : P.card ≤ longest A :=
        le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hpA,hAP⟩)
      exact (Nat.sub_le_sub_left hl _).trans (le_card_sdiff _ _)
    have := card_sdiff_add_card_eq_card hd
    have := sum_erase_add _ deficit ha
    omega

theorem prime_power_deficit {p k : ℕ} (hF : Admissible n F) (hs : S ⊆ F) (huv : u < v)
    (hp : ∀ A ∈ S, u ∈ A ∧ v ∈ A) (hb : ∀ A ∈ S, A ⊆ U)
    (hprime : p.Prime) (hgap : v-u = p^k) :
    ∑ A ∈ S, deficit A ≤ U.card-2 := by
  refine chain_deficit hF hs huv hp hb ?_
  intro A _ B _ d e hd he
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow hprime).mp (hgap ▸ hd.1 : d ∣ p^k)
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hprime).mp (hgap ▸ he.1 : e ∣ p^k)
  rcases le_total i j with h|h
  · exact Or.inl (pow_dvd_pow p h)
  · exact Or.inr (pow_dvd_pow p h)

/- A failure on any retained board has a subfamily on its own union
where no row can be removed by charging its private sites. -/
set_option maxHeartbeats 700000 in
theorem clipped_obstruction {j H : ℕ} (hF : Admissible n F) (hs : S ⊆ F) (huv : u < v)
    (hp : ∀ A ∈ S, u ∈ A ∧ v ∈ A) (hb : ∀ A ∈ S, A ⊆ U)
    (hfail : U.card-2 + H < ∑ A ∈ S, min j (deficit A)) :
    ∃ T ⊆ S, T.Nonempty ∧ (T.biUnion id).card-2 + H < ∑ A ∈ T, min j (deficit A) ∧
      ∀ A ∈ T, (A \ (T.erase A).biUnion id).card < min j (deficit A) ∧
        ∃ d, Finest A u v d ∧ ∃ B ∈ T, ¬ positiveRun B u v d := by
  let w := fun A => min j (deficit A)
  let Bad := fun T : Finset (Finset ℕ) => (T.biUnion id).card-2 + H < ∑ A ∈ T, w A
  have hle : S.biUnion id ⊆ U := by
    intro x hx
    obtain ⟨A,ha,hx⟩ := mem_biUnion.mp hx
    exact hb A ha hx
  have hS : Bad S := lt_of_le_of_lt (Nat.add_le_add_right
    (Nat.sub_le_sub_right (card_le_card hle) 2) H) hfail
  obtain ⟨T,ht,hmin⟩ := exists_min_image (S.powerset.filter Bad) Finset.card
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hS⟩⟩
  obtain ⟨ht,hbad⟩ := mem_filter.mp ht
  have sub := mem_powerset.mp ht
  unfold Bad at hbad
  have hn : T.Nonempty := by
    refine nonempty_iff_ne_empty.mpr (fun he => ?_)
    rw [he,sum_empty] at hbad
    exact Nat.not_lt_zero _ hbad
  refine ⟨T,sub,hn,hbad,?_⟩
  intro A ha
  let V := (T.erase A).biUnion id
  have sub' := erase_subset A T
  have hgood : ∑ B ∈ T.erase A, w B ≤ V.card-2 + H := by
    refine le_of_not_gt (fun hh => ?_)
    have := hmin (T.erase A) (mem_filter.mpr ⟨mem_powerset.mpr (sub'.trans sub),hh⟩)
    exact (not_le_of_gt (card_erase_lt_of_mem ha)) this
  have hu : A ∪ V = T.biUnion id := by
    unfold V
    calc
      _ = (insert A (T.erase A)).biUnion id := by simp only [biUnion_insert,id_eq]
      _ = _ := by rw [insert_erase ha]
  have hcard := card_sdiff_add_card A V
  rw [hu] at hcard
  have ha' := hp A (sub ha)
  have hv : 2 ≤ (T.biUnion id).card := by
    apply (card_pair huv.ne).ge.trans
    exact card_le_card ((show ({u,v} : Finset ℕ) ⊆ A by
      simp [insert_subset_iff,ha'.1,ha'.2]).trans (fun _ hx => mem_biUnion.mpr ⟨A,ha,hx⟩))
  have hv' : 2 ≤ V.card ∨ T.erase A = ∅ := by
    rcases (T.erase A).eq_empty_or_nonempty with he|⟨B,hb'⟩
    · exact Or.inr he
    have hb'' := hp B (sub (sub' hb'))
    left
    apply (card_pair huv.ne).ge.trans
    exact card_le_card ((show ({u,v} : Finset ℕ) ⊆ B by
      simp [insert_subset_iff,hb''.1,hb''.2]).trans (fun _ hx => mem_biUnion.mpr ⟨B,hb',hx⟩))
  have hi := sum_erase_add T w ha
  have hfee : (A \ V).card < w A := by
    rcases hv' with h|h
    · omega
    have he : V = ∅ := by simp [V,h]
    have hz : ∑ B ∈ T.erase A, w B = 0 := by simp [h]
    have hh : 2 ≤ longest A :=
      (card_pair huv.ne).ge.trans (le_sup (f := Finset.card) (mem_filter.mpr
        ⟨mem_powerset.mpr (by simp [insert_subset_iff,ha'.1,ha'.2]),
          nonemptyAP_of_card_le_two ⟨u,by simp⟩ (card_pair huv.ne).le⟩))
    have hf : w A ≤ A.card - longest A := min_le_right _ _
    rw [he,sdiff_empty,card_empty] at hcard
    omega
  obtain ⟨d,hd⟩ := finest_exists huv ha'.1 ha'.2
  refine ⟨hfee,d,hd,?_⟩
  refine Classical.byContradiction (fun hno => ?_)
  have hall : ∀ B ∈ T, positiveRun B u v d :=
    fun B hb' => Classical.byContradiction (fun he => hno ⟨B,hb',he⟩)
  obtain ⟨P,hpa,hap,_,_,hshare⟩ := finest_shared hF (sub.trans hs) huv
    (fun B h => hp B (sub h)) ha hd hall
  have hsub : A \ P ⊆ A \ V := by
    intro x hx
    obtain ⟨hx,ho⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨hx,?_⟩
    intro hvx
    obtain ⟨B,hb',hx'⟩ := mem_biUnion.mp hvx
    exact ho (hshare B (sub' hb') (mem_erase.mp hb').1 (mem_inter.mpr ⟨hx,hx'⟩))
  have hl : P.card ≤ longest A :=
    le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hpa,hap⟩)
  exact (not_le_of_gt hfee) ((min_le_right _ (deficit A)).trans
    ((Nat.sub_le_sub_left hl _).trans ((le_card_sdiff _ _).trans (card_le_card hsub))))

#print axioms clipped_obstruction
#print axioms finest_shared
#print axioms chain_deficit
#print axioms prime_power_deficit
end Erdos272.Nonstarred.Cutoff820.AllOrders
