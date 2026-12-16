import Nonstarred.OneSidedAssemblyLean.RetainedAPs
import Nonstarred.OneSidedAssemblyLean.RetainedWitnesses
import Nonstarred.OneSidedAssemblyLean.MixedSum
import Nonstarred.OneSidedAllocationLean.ClassThreeSum
import Nonstarred.OneSidedAllocationLean.LargeMember105

namespace Erdos272.Nonstarred

open Finset


theorem actual_one_sided_from_attained_ends {n c L R : ℕ} {F E : Finset (Finset ℕ)}
    {B C : Finset ℕ} (hn : 1220000 ≤ n) (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hsize : n.choose 2+2 ≤ F.card) (hcL : c < L) (hLR : L ≤ R) (hRn : R ≤ n)
    (hlarge : ∀ A ∈ F, c ∉ A → (n : ℝ)/12 < (A.card : ℝ))
    (hmin : ∀ A ∈ apAvoiders F c, ∀ x ∈ A, (∀ y ∈ A, x ≤ y) → x ∈ Icc 1 L)
    (hmax : ∀ A ∈ apAvoiders F c, ∀ x ∈ A, (∀ y ∈ A, y ≤ x) → x ∈ Icc R n)
    (hBF : B ∈ F) (hBL : ∀ x ∈ B, L ≤ x) (hCF : C ∈ F) (hCc : c ∉ C)
    (hCR : ∀ x ∈ C, x ≤ R)
    (hcardE : (E.card : ℝ) ≤ n*tailExceptions (Real.log n))
    (hE : ∀ A ∈ rootedMembers (crookedMembers F) c, A ∉ E → hittingDefect A B c) :
    ((F.filter fun A => c ∉ A).card : ℝ) ≤ n*tailAvoiderRatio n (Real.log n) := by
  classical
  let S := retainedOneSidedAPs n c L R F
  let N := retainedOneSidedNonAPs c L R F E
  let APdel := deletedEndpointMembers F {c,L,R} n
  let Pdel := endpointDefectMembers (rootedMembers (crookedMembers F) c) c L R
  let V0 := nonAPAvoiders F c
  let K := Icc 1 (n-1)
  let K3 := Icc 2 (n-1)
  obtain ⟨p,hp⟩ := retained_ap_labels (c := c) (L := L) (R := R) hF
  obtain ⟨Q,owner,hQcard,hQ,hpriv,how⟩ :=
    retained_private_pair_catalogue (E := E) hF hcL hLR hBL hCF hCc hCR hE
  let I₂ := S.filter fun A => p.step A = 1 ∧ c ∉ A
  let I₃ := fun d => S.filter fun A => p.step A = d ∧ R < p.right A
  let I₅ := S.filter fun A => p.step A = 1 ∧ c ∈ A ∧ R < p.right A
  let I₆ := fun d => S.filter fun A => p.step A = d ∧ p.right A ≤ R
  let Q₂ := Q.filter fun q => c < q.1 ∧ q.1 ≤ L ∧ R < q.2
  let Q₄ := Q.filter fun q => L < q.1 ∧ R < q.2
  let Q₅ := Q.filter fun q => q.1 ≤ c ∧ R < q.2
  let Q₆ := fun d => Q.filter fun q => q.2 ≤ R ∧
    (offsetMagnitude c q.1).gcd (offsetMagnitude c q.2) = d
  have hS {A : Finset ℕ} (hA : A ∈ S) : A ∈ F := (mem_filter.mp (mem_sdiff.mp hA).1).1
  have hRange {A : Finset ℕ} (hA : A ∈ S) :=
    retained_ap_ranges hF hcL hLR hBF hBL hmin hmax hA (hp A hA)
  have hScov : S ⊆ I₂ ∪ (K3.biUnion I₃) ∪ I₅ ∪ (K.biUnion I₆) := by
    intro A hA
    obtain ⟨ha,hb,hd,_,havoid,_⟩ := hRange hA
    by_cases hr : p.right A ≤ R
    · exact mem_union_right _ (mem_biUnion.mpr ⟨p.step A,hd,mem_filter.mpr ⟨hA,rfl,hr⟩⟩)
    · by_cases h₁ : p.step A = 1
      · by_cases hh : c ∈ A
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hA,h₁,hh,by omega⟩))
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hA,h₁,hh⟩)))
      · have hd' := mem_Icc.mp hd
        exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
          ⟨p.step A,mem_Icc.mpr ⟨by omega,hd'.2⟩,mem_filter.mpr ⟨hA,rfl,by omega⟩⟩)))
  have hQcov : Q ⊆ Q₂ ∪ Q₄ ∪ Q₅ ∪ K.biUnion Q₆ := by
    intro q hq
    obtain ⟨h₁,h₂,hlt,hn',hne,hL,hR⟩ := hQ _ hq
    by_cases hr : q.2 ≤ R
    · let d := (offsetMagnitude c q.1).gcd (offsetMagnitude c q.2)
      have hx : 0 < offsetMagnitude c q.1 := by unfold offsetMagnitude; omega
      have hle : offsetMagnitude c q.1 ≤ n-1 := by
        have hcn := (mem_Icc.mp hc).2
        have hc₁ := (mem_Icc.mp hc).1
        unfold offsetMagnitude
        omega
      have hd : d ∈ K := mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ hx,
        (Nat.le_of_dvd hx (Nat.gcd_dvd_left _ _)).trans hle⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨d,hd,mem_filter.mpr ⟨hq,hr,rfl⟩⟩)
    · by_cases ha : q.1 ≤ c
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hq,ha,by omega⟩))
      · by_cases hb : q.1 ≤ L
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr
            ⟨hq,by omega,hb,by omega⟩)))
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr
            ⟨hq,by omega,by omega⟩)))
  have h₂A : (I₂.card : ℝ)+Q₂.card ≤ (L-c : ℕ)*(n-R : ℕ)+4*(n : ℝ) := by
    have hmap : (I₂.image p.endpoints).card = I₂.card := by
      apply card_image_of_injOn
      intro A hA D hD he
      obtain ⟨hA',hdA,_⟩ := mem_filter.mp hA
      obtain ⟨hD',hdD,_⟩ := mem_filter.mp hD
      exact APLabels.injective_on_step (hp A hA') (hp D hD') (hdA.trans hdD.symm) he
    have hI₂ : I₂.image p.endpoints ⊆ Ioc c L ×ˢ Ioc R n := by
      intro q hq
      obtain ⟨A,hA,rfl⟩ := mem_image.mp hq
      obtain ⟨hA',hd,hav⟩ := mem_filter.mp hA
      obtain ⟨ha,hb,_,_,hbR,hac⟩ := hRange hA'
      exact mem_product.mpr ⟨mem_Ioc.mpr ⟨hac hd hav,(mem_Icc.mp ha).2⟩,
        mem_Ioc.mpr ⟨hbR hav,(mem_Ioc.mp hb).2⟩⟩
    have hQ₂ : Q₂ ⊆ Ioc c L ×ˢ Ioc R n := by
      intro q hq
      obtain ⟨hq',hci,hiL,hr⟩ := mem_filter.mp hq
      exact mem_product.mpr ⟨mem_Ioc.mpr ⟨hci,hiL⟩,mem_Ioc.mpr ⟨hr,(hQ _ hq').2.2.2.1⟩⟩
    have h := actual_class_two_grouping (n := n) owner hRn hcL.le hLR hF hI₂ hQ₂ (by
      intro q hq
      obtain ⟨A,hA,rfl⟩ := mem_image.mp hq
      obtain ⟨hA',hd,_⟩ := mem_filter.mp hA
      have hP := hp A hA'
      have he := (p.progression A hP).interval_of_step_one hd
      rw [← APLabels.right_eq_stop hP] at he
      exact he ▸ hS hA') (fun q hq => by
        obtain ⟨hq',hci,hiL,hr⟩ := mem_filter.mp hq
        exact how q hq' hci hiL hr)
    rw [hmap] at h
    exact_mod_cast h
  have h₃A : (∑ j ∈ K3, ((I₃ j).card : ℝ)) ≤
      (mixedAlpha-1)*L*(n-R : ℕ)+2*(n : ℝ)*(1+Real.log n) := by
    -- The extra step n is empty, so the full step sum gives the same upper bound.
    have h := class_three_sum_of_endpoint_rectangles hF hLR I₃
      (fun _ _ _ hA => hS (mem_filter.mp hA).1) (by
        intro d hd A hA
        obtain ⟨hA',hstep,hR⟩ := mem_filter.mp hA
        have hP := hp A hA'
        have hr := hRange hA'
        refine ⟨p.left A,p.len A,by have := hP.2.1; omega,hr.1,?_,?_⟩
        · rw [← hstep,← hP.2.2.1]
          exact mem_Ioc.mpr ⟨hR,(mem_Ioc.mp hr.2.1).2⟩
        · rw [← hstep]
          exact hP.2.2.2)
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)).trans h
    exact fun d hd => mem_Icc.mpr ⟨(mem_Icc.mp hd).1,(mem_Icc.mp hd).2.trans (Nat.sub_le _ _)⟩
  have h₄A : (Q₄.card : ℝ) ≤ (R-L : ℕ)*(n-R : ℕ) := by
    exact_mod_cast class_four_cross_slots (L := L) (R := R) (n := n) (Q := Q₄) (by
      intro q hq
      obtain ⟨hq',hL,hR⟩ := mem_filter.mp hq
      obtain ⟨_,hqR,_,hqn,_,_,_⟩ := hQ _ hq'
      exact mem_product.mpr ⟨mem_Ioc.mpr ⟨hL,hqR⟩,mem_Ioc.mpr ⟨hR,hqn⟩⟩)
  have h₅A : (Q₅.card : ℝ)+(I₅.card : ℝ) ≤ c*(n-R : ℕ) := by
    have he : (I₅.image p.endpoints).card = I₅.card := by
      apply card_image_of_injOn
      intro A hA D hD he
      obtain ⟨hA',ha,_,_⟩ := mem_filter.mp hA
      obtain ⟨hD',hd,_,_⟩ := mem_filter.mp hD
      exact APLabels.injective_on_step (hp A hA') (hp D hD') (ha.trans hd.symm) he
    have h := class_five_joint_slots (n := n) (c := c) (R := R) (F := F)
      (Q := Q₅) (T := I₅.image p.endpoints) (hcL.le.trans hLR) (by
        intro q hq
        obtain ⟨hq',ha,hb⟩ := mem_filter.mp hq
        obtain ⟨h₁,_,_,h₂,_,_,_⟩ := hQ _ hq'
        exact mem_product.mpr ⟨mem_Icc.mpr ⟨h₁,ha⟩,mem_Ioc.mpr ⟨hb,h₂⟩⟩) (by
        intro q hq
        obtain ⟨A,hA,rfl⟩ := mem_image.mp hq
        obtain ⟨hA',_,hca,hr⟩ := mem_filter.mp hA
        have h := hRange hA'
        exact mem_product.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp h.1).1,h.2.2.2.1 hca⟩,
          mem_Ioc.mpr ⟨hr,(mem_Ioc.mp h.2.1).2⟩⟩)
      (fun _ hq => hpriv _ (mem_filter.mp hq).1) (by
        intro q hq
        obtain ⟨A,hA,rfl⟩ := mem_image.mp hq
        obtain ⟨hA',hd,_,_⟩ := mem_filter.mp hA
        have hP := hp A hA'
        have he := (p.progression A hP).interval_of_step_one hd
        rw [← APLabels.right_eq_stop hP] at he
        exact he ▸ hS hA')
    rw [he] at h
    exact_mod_cast h
  let six := fun d => ((Q₆ d).card : ℝ)+(I₆ d).card
  have hhex (d : ℕ) : ∃ s : ℝ, d ∈ K → 0 ≤ s ∧ s ≤ (R-L : ℕ) ∧
      six d ≤ c*((R-L : ℕ)-s)/(d : ℝ)^2+
        (s*(R : ℝ)-s^2/2)/(mixedAlpha*(d : ℝ)^2)+
          ((n : ℝ)/d)*(3*(harmonic ((n-1)/d) : ℝ)+7) := by
    by_cases hd : d ∈ K
    · have he : ((I₆ d).image p.endpoints).card = (I₆ d).card := by
        apply card_image_of_injOn
        intro A hA D hD he
        obtain ⟨hA',ha,_⟩ := mem_filter.mp hA
        obtain ⟨hD',hb,_⟩ := mem_filter.mp hD
        exact APLabels.injective_on_step (hp A hA') (hp D hD') (ha.trans hb.symm) he
      obtain ⟨s,hs,hs',h₆⟩ := actual_class_six_at_step (F := F) (mem_Icc.mp hc).1 hcL.le hLR hRn
        (mem_Icc.mp hd).1 (mem_Icc.mp hd).2 (Q₆ d) ((I₆ d).image p.endpoints) (by
          intro q hq
          obtain ⟨hq',hR,hg⟩ := mem_filter.mp hq
          obtain ⟨h₁,_,h₂,_,h₃,h₄,_⟩ := hQ _ hq'
          exact ⟨h₁,h₂,h₃,h₄,hR,hg⟩) (by
          intro q hq
          obtain ⟨A,hA,rfl⟩ := mem_image.mp hq
          obtain ⟨hA',_,hR⟩ := mem_filter.mp hA
          have hr := hRange hA'
          have hca : c ∈ A := by
            by_contra h
            have := hr.2.2.2.2.1 h
            omega
          exact mem_product.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hr.1).1,hr.2.2.2.1 hca⟩,
            mem_Ioc.mpr ⟨(mem_Ioc.mp hr.2.1).1,hR⟩⟩)
        (fun _ hq => hpriv _ (mem_filter.mp hq).1) (by
          intro q hq
          obtain ⟨A,hA,rfl⟩ := mem_image.mp hq
          obtain ⟨hA',hstep,hR⟩ := mem_filter.mp hA
          have hr := hRange hA'
          have hca : c ∈ A := by
            by_contra h
            have := hr.2.2.2.2.1 h
            omega
          let P := p.progression A (hp A hA')
          refine ⟨A,hS hA',P.as_nonemptyAP,hca,P.start_mem,?_,?_⟩
          · change p.right A ∈ A
            rw [APLabels.right_eq_stop (hp A hA')]
            exact P.stop_mem
          · refine ⟨p.left A,p.len A,by have := (hp A hA').2.1; omega,?_⟩
            rw [← hstep]
            exact (hp A hA').2.2.2)
      rw [he] at h₆
      exact ⟨s,fun _ => ⟨hs,hs',h₆⟩⟩
    · exact ⟨0,fun h => (hd h).elim⟩
  choose s hs using hhex
  have hCover : F ⊆ V0 ∪ APdel ∪ Pdel ∪ E ∪ S ∪ N := by
    intro A hA
    by_cases hAP : NonemptyAP A
    · by_cases hdel : A ∈ APdel
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
          (mem_union_right _ hdel))))
      · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hA,hAP⟩,hdel⟩))
    · by_cases hca : c ∈ A
      · by_cases hdel : A ∈ Pdel
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hdel)))
        · by_cases he : A ∈ E
          · exact mem_union_left _ (mem_union_left _ (mem_union_right _ he))
          · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr
              ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hA,hAP⟩,hca⟩,hdel⟩,he⟩)
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
          (mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hA,hca⟩,hAP⟩)))))
  have hFcard : F.card ≤ V0.card+APdel.card+Pdel.card+E.card+S.card+N.card := by
    have h := (card_le_card hCover).trans (card_union_le _ _)
    have h₁ := card_union_le (V0 ∪ APdel ∪ Pdel ∪ E) S
    have h₂ := card_union_le (V0 ∪ APdel ∪ Pdel) E
    have h₃ := card_union_le (V0 ∪ APdel) Pdel
    have h₄ := card_union_le V0 APdel
    omega
  have hScard : S.card ≤ I₂.card+(∑ d ∈ K3, (I₃ d).card)+I₅.card+(∑ d ∈ K, (I₆ d).card) := by
    have h := (card_le_card hScov).trans (card_union_le _ _)
    have h₁ := card_union_le (I₂ ∪ K3.biUnion I₃) I₅
    have h₂ := card_union_le I₂ (K3.biUnion I₃)
    have h₃ : (K3.biUnion I₃).card ≤ ∑ d ∈ K3, (I₃ d).card := card_biUnion_le
    have h₄ : (K.biUnion I₆).card ≤ ∑ d ∈ K, (I₆ d).card := card_biUnion_le
    omega
  have hQcard' : Q.card ≤ Q₂.card+Q₄.card+Q₅.card+(∑ d ∈ K, (Q₆ d).card) := by
    have h := (card_le_card hQcov).trans (card_union_le _ _)
    have h₁ := card_union_le (Q₂ ∪ Q₄) Q₅
    have h₂ := card_union_le Q₂ Q₄
    have h₃ : (K.biUnion Q₆).card ≤ ∑ d ∈ K, (Q₆ d).card := card_biUnion_le
    omega
  have hcover' : (F.card : ℝ) ≤ (V0.card : ℝ)+APdel.card+Pdel.card+E.card+
      ((I₂.card : ℝ)+Q₂.card)+(∑ d ∈ K3, ((I₃ d).card : ℝ))+Q₄.card+
      ((Q₅.card : ℝ)+I₅.card)+∑ d ∈ K, six d := by
    have hF' : (F.card : ℝ) ≤ (V0.card : ℝ)+APdel.card+Pdel.card+E.card+S.card+Q.card := by
      rw [hQcard]
      exact_mod_cast hFcard
    have hS' : (S.card : ℝ) ≤ (I₂.card : ℝ)+(∑ d ∈ K3, ((I₃ d).card : ℝ))+I₅.card+
        (∑ d ∈ K, ((I₆ d).card : ℝ)) := by exact_mod_cast hScard
    have hQ' : (Q.card : ℝ) ≤ (Q₂.card : ℝ)+Q₄.card+Q₅.card+
        (∑ d ∈ K, ((Q₆ d).card : ℝ)) := by exact_mod_cast hQcard'
    dsimp [six]
    rw [sum_add_distrib]
    linarith only [hF',hS',hQ']
  have hnon : (V0.card : ℝ) ≤ 105*n := (actual_non_ap_avoider_bound hn hF hlarge).le
  have happ : (APdel.card : ℝ) ≤ 3*(n : ℝ)*(1+Real.log n) := by
    have h := ap_endpoint_deletion hF {c,L,R} (by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hc
      · exact mem_Icc.mpr ⟨by omega,by omega⟩
      · exact mem_Icc.mpr ⟨by omega,by omega⟩)
    have hcard : (({c,L,R} : Finset ℕ).card : ℝ) ≤ 3 := by
      exact_mod_cast (show ({c,L,R} : Finset ℕ).card ≤ 3 from
        (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1) |>.trans (by simp))
    have H₀ : 0 ≤ 1+Real.log (n : ℝ) := by
      have h := Real.log_nonneg (show 1 ≤ (n : ℝ) by exact_mod_cast (show 1 ≤ n by omega))
      linarith
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (by positivity)) H₀)
  have hpair : (Pdel.card : ℝ) ≤ 2*n := by
    exact_mod_cast (endpoint_defect_members_count (L := L) (R := R) hF hc
      ((filter_subset _ _).trans (filter_subset _ _)))
  have hcount := one_sided_six_class_sum six s (show 1 ≤ n by omega) hLR (fun _ h => h)
    hcover' hnon happ hpair hcardE h₂A h₃A h₄A h₅A hcL.le
    (fun d hd => (hs d hd).2.2)
  exact actual_one_sided_avoider_budget_from_allocation K s hn hF hsize hcL.le hLR hRn
    hlarge hmin hmax hnon (fun d hd => (hs d hd).2.1) hcount

#print axioms actual_one_sided_from_attained_ends

end Erdos272.Nonstarred
