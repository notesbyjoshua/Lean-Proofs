import Nonstarred.CenterCountsLean.GapCore
import Nonstarred.Basic
import Mathlib.Data.Nat.Prime.Basic
import Nonstarred.OneSidedAssemblyLean.ExceptionGeometry

namespace Erdos272.Nonstarred.Cutoff820

open Finset

theorem fixed_pair_consecutive_in_members_bound {n u v : ℕ}
    {U : Finset ℕ} {F S : Finset (Finset ℕ)}
    (hF : Admissible n F) (hSF : S ⊆ F) (huv : u < v)
    (hu : u ∈ U) (hv : v ∈ U)
    (hU : ∀ A ∈ S, A ⊆ U)
    (hpair : ∀ A ∈ S, u ∈ A ∧ v ∈ A)
    (hgap : ∀ A ∈ S, ∀ x ∈ A, u < x → x < v → False)
    (hcrooked : ∀ A ∈ S, ¬NonemptyAP A) :
    S.card ≤ U.card-2 := by
  classical
  have hex (A : Finset ℕ) : ∃ w, A ∈ S →
      w ∈ (U.erase u).erase v ∧
      (DefectiveTriple A w u v ∨ DefectiveTriple A u v w) := by
    by_cases hA : A ∈ S
    · obtain ⟨huA,hvA⟩ := hpair A hA
      obtain ⟨a,k,hk,hr⟩ := gapCore_is_progression huA hvA huv (hgap A hA)
      have hAP : NonemptyAP (gapCore A u v) := ⟨a,v-u,k,by omega,hk,hr⟩
      have hsub : gapCore A u v ⊆ A := filter_subset _ _
      have hn : (A \ gapCore A u v).Nonempty := by
        by_cases h : (A \ gapCore A u v).Nonempty
        · exact h
        exfalso
        have hrev : A ⊆ gapCore A u v := by
          intro x hx
          by_contra hno
          exact h ⟨x,mem_sdiff.mpr ⟨hx,hno⟩⟩
        exact hcrooked A hA ((subset_antisymm hsub hrev) ▸ hAP)
      obtain ⟨w,hw⟩ := hn
      obtain ⟨hwA,hw'⟩ := mem_sdiff.mp hw
      have hd := outside_gapCore_defective hwA huA hvA huv (hgap A hA) hw'
      have hwne : w ≠ u ∧ w ≠ v := by
        rcases hd with h | h
        · exact ⟨h.1.ne,(h.1.trans h.2.1).ne⟩
        · exact ⟨(h.1.trans h.2.1).ne',h.2.1.ne'⟩
      exact ⟨w,fun _ => ⟨mem_erase.mpr ⟨hwne.2,mem_erase.mpr ⟨hwne.1,hU A hA hwA⟩⟩,hd⟩⟩
    · exact ⟨0,fun h => (hA h).elim⟩
  choose f hf using hex
  have hb : S.card ≤ ((U.erase u).erase v).card := by
    apply card_le_card_of_injOn f (fun A hA => (hf A hA).1)
    intro A hA B hB he
    by_cases hne : A = B
    · exact hne
    exfalso
    have heq : f A = f B := he
    obtain ⟨huB,hvB⟩ := hpair B hB
    have hwB : f A ∈ B := by
      rw [heq]
      rcases (hf B hB).2 with hd | hd
      · exact hd.2.2.1
      · exact hd.2.2.2.2.1
    rcases (hf A hA).2 with hd | hd
    · exact defectiveTriple_private hF.1.1 (hSF hA) (hSF hB) hne hd ⟨hwB,huB,hvB⟩
    · exact defectiveTriple_private hF.1.1 (hSF hA) (hSF hB) hne hd ⟨huB,hvB,hwB⟩
  rw [card_erase_of_mem (mem_erase.mpr ⟨huv.ne',hv⟩),card_erase_of_mem hu] at hb
  omega

private theorem prime_gap_hull_interval {u w v : ℕ} (huw : u < w) (hwv : w < v)
    (hp : (v-u).Prime) : tripleHull u w v = Icc u v := by
  have hg : (w-u).gcd (v-u) = 1 := by
    by_contra hbad
    have he := (hp.dvd_iff_eq hbad).mp (Nat.gcd_dvd_right (w-u) (v-u))
    have hd := Nat.gcd_dvd_left (w-u) (v-u)
    rw [← he] at hd
    have := Nat.le_of_dvd (show 0 < w-u by omega) hd
    omega
  simp [tripleHull,hg]

theorem fixed_pair_prime_endpoints_bound {n u v : ℕ}
    {U : Finset ℕ} {F S : Finset (Finset ℕ)}
    (hF : Admissible n F) (hSF : S ⊆ F) (huv : u < v) (hp : (v-u).Prime)
    (hu : u ∈ U) (hv : v ∈ U)
    (hU : ∀ A ∈ S, A ⊆ U) (hinterval : ∀ A ∈ S, A ⊆ Icc u v)
    (hpair : ∀ A ∈ S, u ∈ A ∧ v ∈ A)
    (hcrooked : ∀ A ∈ S, ¬ NonemptyAP A) :
    S.card ≤ U.card - 2 := by
  classical
  have hAP : NonemptyAP (Icc u v) := by
    refine ⟨u,1,v-u+1,by decide,by omega,?_⟩
    intro x
    simp only [Nat.mul_one,mem_Icc]
    constructor
    · intro hx
      exact ⟨x-u,by omega,by omega⟩
    · rintro ⟨i,hi,rfl⟩
      omega
  have hex A : ∃ w, A ∈ S → DefectiveTriple A u w v := by
    by_cases hA : A ∈ S
    · obtain ⟨huA,hvA⟩ := hpair A hA
      have hw : (A \ {u,v}).Nonempty := by
        by_cases hn : (A \ {u,v}).Nonempty
        · exact hn
        · have hsub := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hn)
          exact (hcrooked A hA (nonemptyAP_of_card_le_two ⟨u,huA⟩
            ((card_le_card hsub).trans (card_pair huv.ne).le))).elim
      obtain ⟨w,hw⟩ := hw
      obtain ⟨hwA,hn⟩ := mem_sdiff.mp hw
      have hbounds := mem_Icc.mp (hinterval A hA hwA)
      have hwu : u < w := lt_of_le_of_ne hbounds.1 (by intro h; exact hn (by simp [h]))
      have hwv : w < v := lt_of_le_of_ne hbounds.2 (by intro h; exact hn (by simp [h]))
      have hh := prime_gap_hull_interval hwu hwv hp
      exact ⟨w,fun _ => ⟨hwu,hwv,huA,hwA,hvA,fun hs =>
        hcrooked A hA ((subset_antisymm (hinterval A hA) (hh ▸ hs)).symm ▸ hAP)⟩⟩
    · exact ⟨0,fun h => (hA h).elim⟩
  choose w hw using hex
  have hcount : S.card ≤ ((U.erase u).erase v).card := by
    apply card_le_card_of_injOn w
    · intro A hA
      have hd := hw A hA
      exact mem_erase.mpr ⟨hd.2.1.ne,mem_erase.mpr ⟨hd.1.ne',hU A hA hd.2.2.2.1⟩⟩
    · intro A hA D hD he
      by_cases hn : A = D
      · exact hn
      · have hpD := hpair D hD
        have hwD : w A ∈ D := by
          rw [show w A = w D from he]
          exact (hw D hD).2.2.2.1
        exact (defectiveTriple_private hF.1.1 (hSF hA) (hSF hD) hn (hw A hA)
          ⟨hpD.1,hwD,hpD.2⟩).elim
  rw [card_erase_of_mem (mem_erase.mpr ⟨huv.ne',hv⟩),card_erase_of_mem hu] at hcount
  omega

theorem shared_interval_witness_bound {a b : ℕ} {U : Finset ℕ}
    {S : Finset (Finset ℕ)} (hab : a ≤ b)
    (hU : ∀ A ∈ S, A ⊆ U) (hI : ∀ A ∈ S, Icc a b ⊆ A)
    (hcrooked : ∀ A ∈ S, ¬NonemptyAP A)
    (hconvex : ∀ A ∈ S, ∀ B ∈ S, A ≠ B →
      ∀ x ∈ A ∩ B, ∀ y ∈ A ∩ B, Icc x y ⊆ A ∩ B) :
    S.card ≤ (U \ Icc a b).card := by
  classical
  have hex (A : Finset ℕ) : ∃ z, A ∈ S →
      z ∈ A ∧ ¬ Icc (min a z) (max a z) ⊆ A := by
    by_cases hA : A ∈ S
    · have haA := hI A hA (mem_Icc.mpr ⟨le_rfl,hab⟩)
      have hn : A.Nonempty := ⟨a,haA⟩
      let l := A.min' hn
      let r := A.max' hn
      have hl : l ∈ A := min'_mem _ _
      have hr : r ∈ A := max'_mem _ _
      have hla : l ≤ a := min'_le _ _ haA
      have har : a ≤ r := le_max' _ _ haA
      by_cases hleft : Icc l a ⊆ A
      · by_cases hright : Icc a r ⊆ A
        · exfalso
          apply hcrooked A hA
          have he : A = Icc l r := by
            ext x
            constructor
            · intro hx
              exact mem_Icc.mpr ⟨min'_le _ _ hx,le_max' _ _ hx⟩
            · intro hx
              obtain ⟨hlx,hxr⟩ := mem_Icc.mp hx
              rcases le_total x a with h | h
              · exact hleft (mem_Icc.mpr ⟨hlx,h⟩)
              · exact hright (mem_Icc.mpr ⟨h,hxr⟩)
          rw [he]
          refine ⟨l,1,r-l+1,by decide,by omega,?_⟩
          intro x
          simp only [mem_Icc,mul_one]
          constructor
          · rintro ⟨hx,hy⟩
            exact ⟨x-l,by omega,by omega⟩
          · rintro ⟨j,hj,rfl⟩
            exact ⟨by omega,by omega⟩
        · exact ⟨r,fun _ => ⟨hr,by simpa only [min_eq_left har,max_eq_right har] using hright⟩⟩
      · exact ⟨l,fun _ => ⟨hl,by simpa only [min_eq_right hla,max_eq_left hla] using hleft⟩⟩
    · exact ⟨0,fun h => (hA h).elim⟩
  choose z hz using hex
  apply card_le_card_of_injOn z
  · intro A hA
    obtain ⟨hw,hbad⟩ := hz A hA
    refine mem_sdiff.mpr ⟨hU A hA hw,?_⟩
    intro hwI
    obtain ⟨haw,hwb⟩ := mem_Icc.mp hwI
    apply hbad
    rw [min_eq_left haw,max_eq_right haw]
    exact fun x hx => hI A hA (mem_Icc.mpr ⟨(mem_Icc.mp hx).1,(mem_Icc.mp hx).2.trans hwb⟩)
  · intro A hA B hB he
    by_cases hab' : A = B
    · exact hab'
    exfalso
    have ha : a ∈ A ∩ B := mem_inter.mpr
      ⟨hI A hA (mem_Icc.mpr ⟨le_rfl,hab⟩),hI B hB (mem_Icc.mpr ⟨le_rfl,hab⟩)⟩
    have hw : z A ∈ A ∩ B := mem_inter.mpr ⟨(hz A hA).1,he.symm ▸ (hz B hB).1⟩
    apply (hz A hA).2
    rcases le_total a (z A) with hl | hl
    · rw [min_eq_left hl,max_eq_right hl]
      exact (hconvex A hA B hB hab' a ha _ hw).trans inter_subset_left
    · rw [min_eq_right hl,max_eq_left hl]
      exact (hconvex A hA B hB hab' _ hw a ha).trans inter_subset_left

def PairHasDefect (A : Finset ℕ) (u v : ℕ) : Prop :=
  ∃ w, DefectiveTriple A w u v ∨ DefectiveTriple A u w v ∨ DefectiveTriple A u v w

theorem pair_defect_reserve {n u v : ℕ} {U : Finset ℕ}
    {F S : Finset (Finset ℕ)} (hF : Admissible n F) (hSF : S ⊆ F)
    (hU : ∀ A ∈ S, A ⊆ U) (hpair : ∀ A ∈ S, u ∈ A ∧ v ∈ A) :
    let D := @Finset.filter _ (fun A => PairHasDefect A u v) (Classical.decPred _) S
    ∃ W ⊆ (U.erase u).erase v, W.card = D.card ∧
      ∀ A ∈ S \ D, A ⊆ U \ W := by
  classical
  let D := S.filter (fun A => PairHasDefect A u v)
  let R := S \ D
  let Q := (U.erase u).erase v
  have hDS : D ⊆ S := filter_subset _ _
  have hRS : R ⊆ S := sdiff_subset
  have chooseDefect A : ∃ w, A ∈ D →
      DefectiveTriple A w u v ∨ DefectiveTriple A u w v ∨ DefectiveTriple A u v w := by
    by_cases hA : A ∈ D
    · obtain ⟨w,hw⟩ := (mem_filter.mp hA).2
      exact ⟨w,fun _ => hw⟩
    · exact ⟨0,fun h => (hA h).elim⟩
  choose f hf using chooseDefect
  have hmem A (hA : A ∈ D) : f A ∈ A ∧ f A ≠ u ∧ f A ≠ v := by
    rcases hf A hA with h | h | h
    · exact ⟨h.2.2.1,h.1.ne,(h.1.trans h.2.1).ne⟩
    · exact ⟨h.2.2.2.1,h.1.ne',h.2.1.ne⟩
    · exact ⟨h.2.2.2.2.1,(h.1.trans h.2.1).ne',h.2.1.ne'⟩
  have hprivate A (hA : A ∈ D) B (hB : B ∈ S) (hw : f A ∈ B) : A = B := by
    by_contra hn
    obtain ⟨huB,hvB⟩ := hpair B hB
    rcases hf A hA with h | h | h
    · exact defectiveTriple_private hF.1.1 (hSF (hDS hA)) (hSF hB) hn h ⟨hw,huB,hvB⟩
    · exact defectiveTriple_private hF.1.1 (hSF (hDS hA)) (hSF hB) hn h ⟨huB,hw,hvB⟩
    · exact defectiveTriple_private hF.1.1 (hSF (hDS hA)) (hSF hB) hn h ⟨huB,hvB,hw⟩
  let W := D.image f
  have hW : W ⊆ Q := by
    intro z hz
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hz
    obtain ⟨hm,hnu,hnv⟩ := hmem A hA
    exact mem_erase.mpr ⟨hnv,mem_erase.mpr ⟨hnu,hU A (hDS hA) hm⟩⟩
  have hWcard : W.card = D.card := by
    apply card_image_of_injOn
    intro A hA B hB he
    exact hprivate A hA B (hDS hB) (show f A ∈ B by
      rw [show f A = f B from he]
      exact (hmem B hB).1)
  have hRboard : ∀ A ∈ R, A ⊆ U \ W := by
    intro A hA z hz
    refine mem_sdiff.mpr ⟨hU A (hRS hA) hz,?_⟩
    intro hzW
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hzW
    exact (mem_sdiff.mp hA).2 (hprivate B hB A (hRS hA) hz ▸ hB)
  exact ⟨W,hW,hWcard,hRboard⟩

theorem fixed_pair_divisor_chain_board_bound {n u v : ℕ} {U : Finset ℕ}
    {F S : Finset (Finset ℕ)} (hF : Admissible n F) (hSF : S ⊆ F)
    (huv : u < v)
    (hchain : ∀ d e : ℕ, d ∣ v-u → e ∣ v-u → d ∣ e ∨ e ∣ d)
    (hu : u ∈ U) (hv : v ∈ U)
    (hU : ∀ A ∈ S, A ⊆ U) (hpair : ∀ A ∈ S, u ∈ A ∧ v ∈ A)
    (hcrooked : ∀ A ∈ S, ¬ NonemptyAP A) :
    S.card ≤ U.card - 2 := by
  classical
  let D := S.filter (fun A => PairHasDefect A u v)
  let R := S \ D
  let Q := (U.erase u).erase v
  have hDS : D ⊆ S := filter_subset _ _
  have hRS : R ⊆ S := sdiff_subset
  obtain ⟨W,hW,hWcard,hRboard⟩ := pair_defect_reserve hF hSF hU hpair
  change W ⊆ Q at hW
  change W.card = D.card at hWcard
  have hex A : ∃ d z : ℕ, A ∈ R →
      0 < d ∧ d ∣ v-u ∧ positiveRun A u v d ∧ z ∈ A ∧ z ≠ u ∧ z ≠ v ∧
        (DefectiveTriple A z u (u+d) ∨ DefectiveTriple A u (u+d) z) := by
    by_cases hA : A ∈ R
    · have hAS := hRS hA
      obtain ⟨huA,hvA⟩ := hpair A hAS
      have hno : ¬ PairHasDefect A u v := fun h =>
        (mem_sdiff.mp hA).2 (mem_filter.mpr ⟨hAS,h⟩)
      let M := (v-u).divisors.filter (positiveRun A u v)
      have hm : 0 < v-u := by omega
      have hM {d : ℕ} : d ∈ M ↔ d ∣ v-u ∧ positiveRun A u v d := by
        simp [M,Nat.mem_divisors,hm.ne']
      have hrun x (hx : x ∈ A) : positiveRun A u v ((v-u).gcd (offsetMagnitude u x)) :=
        right_anchor_generated_run_of_hulls huA hvA huv
          (fun hl => Classical.byContradiction (fun hn => hno ⟨x,Or.inl ⟨hl,huv,hx,huA,hvA,hn⟩⟩))
          (fun hl hr => Classical.byContradiction (fun hn => hno ⟨x,Or.inr (Or.inl ⟨hl,hr,huA,hx,hvA,hn⟩)⟩))
          (fun hr => Classical.byContradiction (fun hn => hno ⟨x,Or.inr (Or.inr ⟨huv,hr,huA,hvA,hx,hn⟩)⟩))
      have hnM : M.Nonempty :=
        ⟨_,hM.mpr ⟨Nat.gcd_dvd_left _ _,hrun u huA⟩⟩
      let d := M.min' hnM
      obtain ⟨hdm,hdR⟩ := hM.mp (min'_mem M hnM)
      have hd : 0 < d := Nat.pos_of_dvd_of_pos hdm hm
      have hdu : u+d ≤ v := by have := Nat.le_of_dvd hm hdm; omega
      have hnext : u+d ∈ A := hdR _ (mem_Icc.mpr ⟨by omega,hdu⟩) (by
        change d ∣ u+d-u
        simp only [Nat.add_sub_cancel_left,dvd_refl])
      have hgap x (hx : x ∈ A) (hl : u < x) (hr : x < u+d) : False := by
        let e := (v-u).gcd (offsetMagnitude u x)
        have hem : e ∣ v-u := Nat.gcd_dvd_left _ _
        have he : 0 < e := Nat.pos_of_dvd_of_pos hem hm
        have hmin : d ≤ e := min'_le M e (hM.mpr ⟨hem,hrun x hx⟩)
        have hde : d ∣ e := by
          rcases hchain d e hdm hem with h | h
          · exact h
          · rw [le_antisymm (Nat.le_of_dvd hd h) hmin]
        have hmag : offsetMagnitude u x = x-u := by unfold offsetMagnitude; omega
        have hdx : d ∣ x-u := hmag ▸ hde.trans (Nat.gcd_dvd_right _ _)
        have := Nat.le_of_dvd (show 0 < x-u by omega) hdx
        omega
      obtain ⟨a,k,hk,hr⟩ := gapCore_is_progression huA hnext (by omega) hgap
      have hAP : NonemptyAP (gapCore A u (u+d)) :=
        ⟨a,d,k,hd,hk,by simpa only [Nat.add_sub_cancel_left] using hr⟩
      have hmissing : (A \ gapCore A u (u+d)).Nonempty := by
        by_cases h : (A \ gapCore A u (u+d)).Nonempty
        · exact h
        · exact (hcrooked A hAS ((subset_antisymm (filter_subset _ _)
            (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp h))) ▸ hAP)).elim
      obtain ⟨z,hz⟩ := hmissing
      obtain ⟨hzA,hzout⟩ := mem_sdiff.mp hz
      have hdef := outside_gapCore_defective hzA huA hnext (by omega : u < u+d) hgap hzout
      have hvCore : v ∈ gapCore A u (u+d) := by
        apply mem_filter.mpr
        by_cases he : v = u+d
        · exact ⟨hvA,Or.inr (Or.inl he)⟩
        refine ⟨hvA,Or.inr (Or.inr (Or.inr ⟨by omega,?_⟩))⟩
        intro y hy
        obtain ⟨hi,hy⟩ := mem_filter.mp hy
        change (u+d-u).gcd (v-u) ∣ y-u at hy
        rw [Nat.add_sub_cancel_left,Nat.gcd_eq_left_iff_dvd.mpr hdm] at hy
        exact hdR y hi hy
      exact ⟨d,z,fun _ => ⟨hd,hdm,hdR,hzA,
        fun he => hzout (he.symm ▸ mem_filter.mpr ⟨huA,Or.inl rfl⟩),
        fun he => hzout (he.symm ▸ hvCore),hdef⟩⟩
    · exact ⟨0,0,fun h => (hA h).elim⟩
  choose d z hz using hex
  have hRcount : R.card ≤ (Q \ W).card := by
    apply card_le_card_of_injOn z
    · intro A hA
      obtain ⟨_,_,_,hzA,hzu,hzv,_⟩ := hz A hA
      obtain ⟨hzU,hzW⟩ := mem_sdiff.mp (hRboard A hA hzA)
      exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hzv,mem_erase.mpr ⟨hzu,hzU⟩⟩,hzW⟩
    · have hordered A (hA : A ∈ R) B (hB : B ∈ R) (hdiv : d B ∣ d A)
          (hzAB : z A = z B) : A = B := by
        apply Classical.byContradiction
        intro hne
        obtain ⟨_,hdA,_,_,_,_,hdef⟩ := hz A hA
        obtain ⟨_,_,hBR,hzB,_,_,_⟩ := hz B hB
        have huB := (hpair B (hRS hB)).1
        have hnB : u+d A ∈ B := hBR _ (mem_Icc.mpr ⟨by omega,by
          have := Nat.le_of_dvd (show 0 < v-u by omega) hdA
          omega⟩) (by simpa using hdiv)
        have hwB : z A ∈ B := hzAB.symm ▸ hzB
        rcases hdef with h | h
        · exact defectiveTriple_private hF.1.1 (hSF (hRS hA)) (hSF (hRS hB)) hne h ⟨hwB,huB,hnB⟩
        · exact defectiveTriple_private hF.1.1 (hSF (hRS hA)) (hSF (hRS hB)) hne h ⟨huB,hnB,hwB⟩
      intro A hA B hB he
      change z A = z B at he
      rcases hchain _ _ (hz A hA).2.1 (hz B hB).2.1 with h | h
      · exact (hordered B hB A hA h he.symm).symm
      · exact hordered A hA B hB h he
  have hsplit : R.card + D.card = S.card := card_sdiff_add_card_eq_card hDS
  have hQsplit : (Q \ W).card + W.card = Q.card := card_sdiff_add_card_eq_card hW
  have hQcard : Q.card = U.card - 2 := by
    dsimp [Q]
    rw [card_erase_of_mem (mem_erase.mpr ⟨huv.ne',hv⟩),card_erase_of_mem hu]
    omega
  omega

theorem fixed_pair_prime_power_gap_board_bound {n u v p k : ℕ} {U : Finset ℕ}
    {F S : Finset (Finset ℕ)} (hF : Admissible n F) (hSF : S ⊆ F)
    (huv : u < v) (hp : p.Prime) (hpow : v-u = p^k) (hu : u ∈ U) (hv : v ∈ U)
    (hU : ∀ A ∈ S, A ⊆ U) (hpair : ∀ A ∈ S, u ∈ A ∧ v ∈ A)
    (hcrooked : ∀ A ∈ S, ¬ NonemptyAP A) :
    S.card ≤ U.card - 2 := by
  refine fixed_pair_divisor_chain_board_bound hF hSF huv ?_ hu hv hU hpair hcrooked
  rw [hpow]
  intro d e hd he
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp he
  rcases le_total i j with h | h
  · exact Or.inl (pow_dvd_pow p h)
  · exact Or.inr (pow_dvd_pow p h)

theorem long_ap_convex {n : ℕ} {P : Finset ℕ} (hP : P ⊆ Icc 1 n)
    (hAP : NonemptyAP P) (hcard : (n+1)/2 < P.card) :
    ∀ x ∈ P, ∀ y ∈ P, Icc x y ⊆ P := by
  obtain ⟨a,d,k,hd,hk,hr⟩ := hAP
  have hcard' : P.card = k := by
    have he : P = (range k).image (fun i => a+i*d) := by
      ext x
      simp only [hr,mem_image,mem_range]
      exact exists_congr fun _ => and_congr_right fun _ => eq_comm
    rw [he,card_image_of_injective,card_range]
    intro i j he
    exact (Nat.mul_left_inj hd.ne').mp (Nat.add_left_cancel he)
  have ha : 1 ≤ a := (mem_Icc.mp (hP ((hr a).mpr ⟨0,hk,by simp⟩))).1
  have hb : a+(k-1)*d ≤ n :=
    (mem_Icc.mp (hP ((hr _).mpr ⟨k-1,by omega,rfl⟩))).2
  have hd1 : d = 1 := by
    by_contra! h
    have hm := Nat.mul_le_mul_left (k-1) (show 2 ≤ d by omega)
    rw [Nat.mul_comm (k-1) 2] at hm
    rw [hcard'] at hcard
    omega
  subst d
  intro x hx y hy w hw
  obtain ⟨i,hi,hxi⟩ := (hr x).mp hx
  obtain ⟨j,hj,hyj⟩ := (hr y).mp hy
  obtain ⟨hxw,hwy⟩ := mem_Icc.mp hw
  simp only [Nat.mul_one] at hxi hyj
  exact (hr w).mpr ⟨w-a,by omega,by simp only [Nat.mul_one]; omega⟩

theorem long_label_crooked_bound {n : ℕ} {F S : Finset (Finset ℕ)} {U K : Finset ℕ}
    (hF : Admissible n F) (hSF : S ⊆ F) (hlarge : (n+1)/2 < K.card)
    (hsub : ∀ A ∈ S, K ⊆ A ∧ A ⊆ U ∧ ¬NonemptyAP A) :
    S.card ≤ max 1 (U.card-K.card) := by
  classical
  by_cases hfew : S.card ≤ 1
  · exact hfew.trans (le_max_left _ _)
  have hK : K.Nonempty := card_pos.mp (by omega)
  let a := K.min' hK
  let b := K.max' hK
  have ha : a ∈ K := min'_mem _ _
  have hb : b ∈ K := max'_mem _ _
  have hab : a ≤ b := min'_le _ _ hb
  have hconvex (A : Finset ℕ) (hA : A ∈ S) (B : Finset ℕ) (hB : B ∈ S)
      (hne : A ≠ B) : ∀ x ∈ A ∩ B, ∀ y ∈ A ∩ B, Icc x y ⊆ A ∩ B := by
    have hKAB : K ⊆ A ∩ B := fun x hx =>
      mem_inter.mpr ⟨(hsub A hA).1 hx,(hsub B hB).1 hx⟩
    exact long_ap_convex (fun x hx => mem_Icc.mpr (hF.1.1.1 A (hSF hA) x (mem_inter.mp hx).1))
      (hF.1.1.2 A (hSF hA) B (hSF hB) hne) (hlarge.trans_le (card_le_card hKAB))
  have hI (A : Finset ℕ) (hA : A ∈ S) : Icc a b ⊆ A := by
    have hlt : ({A} : Finset (Finset ℕ)).card < S.card := by simp only [card_singleton]; omega
    obtain ⟨B,hB,hBA⟩ := exists_mem_not_mem_of_card_lt_card hlt
    have hne : A ≠ B := fun he => hBA (mem_singleton.mpr he.symm)
    exact (hconvex A hA B hB hne a (mem_inter.mpr ⟨(hsub A hA).1 ha,(hsub B hB).1 ha⟩)
      b (mem_inter.mpr ⟨(hsub A hA).1 hb,(hsub B hB).1 hb⟩)).trans inter_subset_left
  have hKInterval : K ⊆ Icc a b := fun x hx =>
    mem_Icc.mpr ⟨min'_le _ _ hx,le_max' _ _ hx⟩
  obtain ⟨A,hA⟩ := card_pos.mp (show 0 < S.card by omega)
  have hKU : K ⊆ U := (hsub A hA).1.trans (hsub A hA).2.1
  have hbound := shared_interval_witness_bound hab (fun A hA => (hsub A hA).2.1)
    hI (fun A hA => (hsub A hA).2.2) hconvex
  have hsdiff : U \ Icc a b ⊆ U \ K := fun x hx =>
    mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,fun hxK => (mem_sdiff.mp hx).2 (hKInterval hxK)⟩
  have h := hbound.trans (card_le_card hsdiff)
  have he := card_sdiff_add_card_eq_card hKU
  exact (show S.card ≤ U.card-K.card by omega).trans (le_max_right _ _)

#print axioms long_label_crooked_bound
#print axioms shared_interval_witness_bound

#print axioms fixed_pair_consecutive_in_members_bound
#print axioms fixed_pair_prime_endpoints_bound
#print axioms fixed_pair_divisor_chain_board_bound
#print axioms fixed_pair_prime_power_gap_board_bound

end Erdos272.Nonstarred.Cutoff820
