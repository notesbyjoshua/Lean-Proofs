import Nonstarred.OneSidedAssemblyLean.RetainedAPs
import Nonstarred.MixedAvoiderLean.FamilyCover

namespace Erdos272.Nonstarred

open Finset

theorem fixed_step_nonsingleton_count {n d : ℕ} {F S : Finset (Finset ℕ)}
    (hF : Admissible n F) (hS : S ⊆ F) (hd : 0 < d) (p : APLabels)
    (hp : ∀ A ∈ S, p.Rep A ∧ p.step A = d) :
    (S.card : ℝ) ≤ (n : ℝ)^2/(4*(d : ℝ)^2)+n/(d : ℝ) := by
  classical
  by_cases hne : S.Nonempty
  · have hstep (A : Finset ℕ) (hA : A ∈ S) : APWithStep A d := by
      obtain ⟨hRep,hEq⟩ := hp A hA
      exact ⟨p.left A,p.len A,by have := hRep.2.1; omega,by rw [← hEq]; exact hRep.2.2.2⟩
    obtain ⟨c,hc,hroot⟩ := ap_step_common_point hF hS hne hd hstep
    let l := (c-1)/d
    let r := (n-c)/d
    let box := (Icc 0 l ×ˢ Icc 0 r).erase (0,0)
    let index := fun A => ((c-p.left A)/d,(p.right A-c)/d)
    have hdiv A (hA : A ∈ S) :
        p.left A ≤ c ∧ c ≤ p.right A ∧ d ∣ c-p.left A ∧ d ∣ p.right A-c := by
      obtain ⟨hRep,hEq⟩ := hp A hA
      let P := p.progression A hRep
      have h := (P.mem_iff c).mp (hroot A hA)
      have hlo : p.left A ≤ c := h.1
      have hhi : c ≤ p.right A := by rw [APLabels.right_eq_stop hRep]; exact h.2.1
      have ht : d ∣ c-p.left A := by
        have ht : p.step A ∣ c-p.left A := h.2.2
        rwa [hEq] at ht
      have hright : d ∣ p.right A-p.left A := by
        rw [hRep.2.2.1,hEq,Nat.add_sub_cancel_left]
        exact dvd_mul_left _ _
      refine ⟨hlo,hhi,ht,?_⟩
      have he : p.right A-c = (p.right A-p.left A)-(c-p.left A) := by omega
      rw [he]
      exact Nat.dvd_sub hright ht
    have hpos A (hA : A ∈ S) : p.left A < p.right A := by
      obtain ⟨hRep,hEq⟩ := hp A hA
      rw [hRep.2.2.1,hEq]
      have hk := hRep.2.1
      have := Nat.mul_pos (show 0 < p.len A-1 by omega) hd
      omega
    have hin : ∀ A ∈ S, index A ∈ box := by
      intro A hA
      obtain ⟨hl,hr,h₁,h₂⟩ := hdiv A hA
      have hRep := (hp A hA).1
      let P := p.progression A hRep
      have hlo := (hF.1.1.1 A (hS hA) _ P.start_mem).1
      have hhi := (hF.1.1.1 A (hS hA) _ P.stop_mem).2
      rw [← APLabels.right_eq_stop hRep] at hhi
      change 1 ≤ p.left A at hlo
      refine mem_erase.mpr ⟨?_,mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,
        Nat.div_le_div_right (by omega)⟩,mem_Icc.mpr ⟨Nat.zero_le _,Nat.div_le_div_right (by omega)⟩⟩⟩
      intro he
      have hleft : (c-p.left A)/d = 0 := congrArg Prod.fst he
      have hright : (p.right A-c)/d = 0 := congrArg Prod.snd he
      have hz₁ := Nat.div_mul_cancel h₁
      have hz₂ := Nat.div_mul_cancel h₂
      rw [hleft,zero_mul] at hz₁
      rw [hright,zero_mul] at hz₂
      have := hpos A hA
      omega
    have hinj : Set.InjOn index (↑S : Set (Finset ℕ)) := by
      intro A hA B hB he
      obtain ⟨ha₁,ha₂,ha₃,ha₄⟩ := hdiv A hA
      obtain ⟨hb₁,hb₂,hb₃,hb₄⟩ := hdiv B hB
      have hleft : (c-p.left A)/d = (c-p.left B)/d := congrArg Prod.fst he
      have hright : (p.right A-c)/d = (p.right B-c)/d := congrArg Prod.snd he
      have h₁ := Nat.div_mul_cancel ha₃
      have h₂ := Nat.div_mul_cancel ha₄
      have h₃ := Nat.div_mul_cancel hb₃
      have h₄ := Nat.div_mul_cancel hb₄
      rw [hleft] at h₁
      rw [hright] at h₂
      exact p.injective_on_step (hp A hA).1 (hp B hB).1 ((hp A hA).2.trans (hp B hB).2.symm)
        (Prod.ext (by dsimp [APLabels.endpoints]; omega) (by dsimp [APLabels.endpoints]; omega))
    have hcard := card_le_card_of_injOn index hin hinj
    have hzero : (0,0) ∈ Icc 0 l ×ˢ Icc 0 r := by simp
    change S.card ≤ ((Icc 0 l ×ˢ Icc 0 r).erase (0,0)).card at hcard
    rw [card_erase_of_mem hzero,card_product,Nat.card_Icc,Nat.card_Icc,
      Nat.sub_zero,Nat.sub_zero] at hcard
    have hcount : S.card ≤ l*r+l+r := by
      have he : (l+1)*(r+1) = l*r+l+r+1 := by ring
      rw [he,Nat.add_sub_cancel] at hcard
      exact hcard
    have hcast : (S.card : ℝ) ≤ (l : ℝ)*r+l+r := by exact_mod_cast hcount
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
    have hn : (l : ℝ)+r ≤ (n : ℝ)/d := by
      apply (le_div_iff₀ hd').mpr
      have h₁ := Nat.div_mul_le_self (c-1) d
      have h₂ := Nat.div_mul_le_self (n-c) d
      have cn := (mem_Icc.mp hc).2
      exact_mod_cast (show (l+r)*d ≤ n by dsimp [l,r]; rw [Nat.add_mul]; omega)
    have hsq := mul_le_mul hn hn (by positivity) (by positivity)
    have he : ((n : ℝ)/d)^2/4 = (n : ℝ)^2/(4*(d : ℝ)^2) := by ring
    rw [← he]
    nlinarith only [hcast,hn,hsq,sq_nonneg ((l : ℝ)-r)]
  · simp [not_nonempty_iff_eq_empty.mp hne]
    positivity

theorem non_ap_density_26 {n : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F) (hsize : n.choose 2+2 ≤ F.card) :
    (8875/100000 : ℝ)*(n : ℝ)^2-(1+Real.log n+3/2)*n ≤ (crookedMembers F).card := by
  classical
  let S := F.filter NonemptyAP
  have hex (A : Finset ℕ) : ∃ a b d k : ℕ, A ∈ S →
      0 < d ∧ 2 ≤ k ∧ b = a+(k-1)*d ∧ ∀ x, x ∈ A ↔ ∃ i < k, x = a+i*d := by
    by_cases hA : A ∈ S
    · obtain ⟨hAF,hAP⟩ := mem_filter.mp hA
      obtain ⟨P⟩ := member_progression_exists hF hAF hAP
      exact ⟨P.start,P.stop,P.step,P.len,fun _ => ⟨P.step_pos,P.len_two,rfl,P.spec⟩⟩
    · exact ⟨0,0,0,0,fun h => (hA h).elim⟩
  choose a b d k hp using hex
  let p : APLabels := ⟨a,b,d,k⟩
  let K := Icc 1 n
  let T := fun j => S.filter (fun A => d A = j)
  have hcov : S ⊆ K.biUnion T := by
    intro A hA
    have h := hp A hA
    have hd : d A ≤ n := (MemberProgression.step_bound hF (mem_filter.mp hA).1
      (p.progression A h)).trans (Nat.sub_le _ _)
    exact mem_biUnion.mpr ⟨d A,mem_Icc.mpr ⟨h.1,hd⟩,mem_filter.mpr ⟨hA,rfl⟩⟩
  have hcard : (S.card : ℝ) ≤ ∑ j ∈ K, ((T j).card : ℝ) := by
    exact_mod_cast (card_le_card hcov).trans card_biUnion_le
  have hstep : ∀ j ∈ K, ((T j).card : ℝ) ≤ (n : ℝ)^2/4*(1/(j : ℝ)^2)+n/j := by
    intro j hj
    have hh := fixed_step_nonsingleton_count hF
      (fun A hA => (mem_filter.mp (mem_filter.mp hA).1).1)
      (mem_Icc.mp hj).1 p (fun A hA => ⟨hp A (mem_filter.mp hA).1,(mem_filter.mp hA).2⟩)
    convert hh using 1
    ring
  have hv := sum_le_sum hstep
  rw [sum_add_distrib,← mul_sum] at hv
  have hweight : (∑ j ∈ K, 1/(j : ℝ)^2) ≤ mixedAlpha := by
    have hs : Summable fun j : ℕ => 1/(j : ℝ)^2 := by
      simpa only [one_div] using (Real.summable_nat_pow_inv (p := 2)).2 (by decide)
    exact hs.sum_le_tsum K (fun _ _ => by positivity)
  have hw := mul_le_mul_of_nonneg_left (hweight.trans mixed_alpha_le_1645)
    (show 0 ≤ (n : ℝ)^2/4 by positivity)
  have hh := rooted_window_span_bound K (fun j => (n : ℝ)/j) (fun _ h => h) (fun _ _ => le_rfl)
  have hf : (F.card : ℝ) = (S.card : ℝ)+(crookedMembers F).card := by
    exact_mod_cast (filter_card_add_filter_neg_card_eq_card (s := F) NonemptyAP).symm
  have hsize' : ((n.choose 2 : ℕ) : ℝ) ≤ F.card := by exact_mod_cast (show n.choose 2 ≤ F.card by omega)
  rw [Nat.cast_choose_two] at hsize'
  nlinarith only [hcard,hv,hw,hh,hf,hsize',Nat.cast_nonneg (α := ℝ) n]

#print axioms non_ap_density_26

end Erdos272.Nonstarred
