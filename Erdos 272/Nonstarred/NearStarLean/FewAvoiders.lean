import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Group.Nat.Defs

namespace Erdos272.Nonstarred

open Finset
open scoped BigOperators

abbrev SignedDistance := ℕ × Bool

def omittedAt (U : Finset SignedDistance) (d : ℕ) : ℕ :=
  (U.filter fun x => x.1 = d).card

def doubleDistances (D : Finset ℕ) : Finset ℕ := D.image fun d => 2*d

def MeetsOmissionQuota (D : Finset ℕ) (U : Finset SignedDistance) : Prop :=
  ∀ d ∈ D, 2 ≤ omittedAt U d + omittedAt U (2*d)

private theorem sum_omittedAt (D : Finset ℕ) (U : Finset SignedDistance) :
    (∑ d ∈ D, omittedAt U d) = (U.filter fun x => x.1 ∈ D).card :=
  sum_card_fiberwise_eq_card_filter U D Prod.fst

private theorem sum_double_omittedAt (D : Finset ℕ) (U : Finset SignedDistance) :
    (∑ d ∈ D, omittedAt U (2*d)) = (U.filter fun x => x.1 ∈ doubleDistances D).card := by
  rw [← sum_omittedAt]
  exact (sum_image (fun _ _ _ _ h => by omega)).symm

theorem omission_card_ge_lines {D : Finset ℕ} {U : Finset SignedDistance}
    (hq : MeetsOmissionQuota D U) : D.card ≤ U.card := by
  have h := sum_le_sum fun d hd => hq d hd
  rw [sum_add_distrib, sum_omittedAt, sum_double_omittedAt] at h
  simp only [sum_const, Nat.nsmul_eq_mul] at h
  have h₁ := card_filter_le U (fun x => x.1 ∈ D)
  have h₂ := card_filter_le U (fun x => x.1 ∈ doubleDistances D)
  omega

private theorem tight_omissions {D : Finset ℕ} {U : Finset SignedDistance}
    (hq : MeetsOmissionQuota D U) (he : U.card = D.card) :
    (∀ x ∈ U, x.1 ∈ D ∧ x.1 ∈ doubleDistances D) ∧
      (∀ d ∈ D, omittedAt U d + omittedAt U (2*d) = 2) := by
  classical
  have hj (d : ℕ) (hd : d ∈ D) := hq d hd
  have h := sum_le_sum hj
  rw [sum_add_distrib, sum_omittedAt, sum_double_omittedAt] at h
  simp only [sum_const, Nat.nsmul_eq_mul] at h
  have h₁ := card_filter_le U (fun x => x.1 ∈ D)
  have h₂ := card_filter_le U (fun x => x.1 ∈ doubleDistances D)
  have he₁ : (U.filter fun x => x.1 ∈ D).card = U.card := by omega
  have he₂ : (U.filter fun x => x.1 ∈ doubleDistances D).card = U.card := by omega
  have hsum : (∑ d ∈ D, (omittedAt U d + omittedAt U (2*d))) = ∑ _ ∈ D, (2 : ℕ) := by
    rw [sum_add_distrib, sum_omittedAt, sum_double_omittedAt, he₁, he₂]
    simp [he,Nat.mul_succ]
  refine ⟨fun x hx => ⟨(card_filter_eq_iff.mp he₁) x hx,(card_filter_eq_iff.mp he₂) x hx⟩,
    fun d hd => ?_⟩
  by_contra hne
  have hlt : 2 < omittedAt U d + omittedAt U (2*d) :=
    lt_of_le_of_ne (hq d hd) (Ne.symm hne)
  have hs := sum_lt_sum hj ⟨d,hd,hlt⟩
  exact (not_lt_of_ge hsum.le) hs

private theorem omittedAt_eq_zero {D : Finset ℕ} {U : Finset SignedDistance}
    (hU : ∀ x ∈ U, x.1 ∈ doubleDistances D) {d : ℕ} (hd : d ∉ doubleDistances D) :
    omittedAt U d = 0 := by
  rw [omittedAt,card_filter_eq_zero_iff]
  intro x hx he
  exact hd (he ▸ hU x hx)

private def signSlots (d : ℕ) : Finset SignedDistance := {(d,false),(d,true)}

private theorem fiber_subset_signSlots (U : Finset SignedDistance) (d : ℕ) :
    (U.filter fun x => x.1 = d) ⊆ signSlots d := by
  rintro ⟨k,s⟩ hx
  obtain ⟨_,hk⟩ := mem_filter.mp hx
  change k = d at hk
  subst k
  cases s <;> simp [signSlots]

private theorem signSlots_card (d : ℕ) : (signSlots d).card = 2 := by
  apply card_pair
  simp

theorem minimum_omissions_unique {D : Finset ℕ} {U V : Finset SignedDistance}
    (hD : ∀ d ∈ D, 0 < d) (hU : MeetsOmissionQuota D U) (hV : MeetsOmissionQuota D V)
    (hu : U.card = D.card) (hv : V.card = D.card) : U = V := by
  obtain ⟨huSupp,huEq⟩ := tight_omissions hU hu
  obtain ⟨hvSupp,hvEq⟩ := tight_omissions hV hv
  have counts (d : ℕ) : omittedAt U d = omittedAt V d ∧
      (omittedAt U d = 0 ∨ omittedAt U d = 2) := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      by_cases hd : d ∈ doubleDistances D
      · obtain ⟨k,hk,rfl⟩ := mem_image.mp hd
        obtain ⟨he,hh⟩ := ih k (by have := hD k hk; omega)
        have h₁ := huEq k hk
        have h₂ := hvEq k hk
        exact ⟨by omega,by omega⟩
      · have hzU := omittedAt_eq_zero (fun x hx => (huSupp x hx).2) hd
        have hzV := omittedAt_eq_zero (fun x hx => (hvSupp x hx).2) hd
        exact ⟨hzU.trans hzV.symm,Or.inl hzU⟩
  have fiberEq (d : ℕ) : (U.filter fun x => x.1 = d) = (V.filter fun x => x.1 = d) := by
    obtain ⟨he,hcases⟩ := counts d
    rcases hcases with hz | ht
    · exact (card_eq_zero.mp hz).trans (card_eq_zero.mp (he.symm.trans hz)).symm
    · have hU' := eq_of_subset_of_card_le (fiber_subset_signSlots U d)
        (by rw [signSlots_card]; exact ht.ge)
      have hV' := eq_of_subset_of_card_le (fiber_subset_signSlots V d)
        (by rw [signSlots_card]; exact (he.symm.trans ht).ge)
      exact hU'.trans hV'.symm
  ext x
  have h := congrArg (fun S : Finset SignedDistance => x ∈ S) (fiberEq x.1)
  simpa using h

theorem few_avoider_omission_budget {D : Finset ℕ} {S : Finset SignedDistance}
    {G : Finset (Finset SignedDistance)}
    (hD : ∀ d ∈ D, 0 < d) (hG : G.Nonempty) (h₃ : G.card ≤ 3)
    (hsub : ∀ U ∈ G, U ⊆ S) (hq : ∀ U ∈ G, MeetsOmissionQuota D U) :
    D.card + G.card ≤ S.card + 1 := by
  obtain ⟨U,hU⟩ := hG
  have hmin (V : Finset SignedDistance) (hV : V ∈ G) :=
    omission_card_ge_lines (hq V hV)
  have hmax (V : Finset SignedDistance) (hV : V ∈ G) :=
    card_le_card (hsub V hV)
  have hDS := (hmin U hU).trans (hmax U hU)
  by_cases hfar : D.card+2 ≤ S.card
  · omega
  let T := G.filter fun V => V.card = D.card
  have ht : T.card ≤ 1 := by
    apply card_le_one.mpr
    intro X hX Y hY
    exact minimum_omissions_unique hD
      (hq X (mem_filter.mp hX).1) (hq Y (mem_filter.mp hY).1)
      (mem_filter.mp hX).2 (mem_filter.mp hY).2
  have hsub' : G \ T ⊆ {S} := by
    intro V hV
    obtain ⟨hVG,hVT⟩ := mem_sdiff.mp hV
    have hne : V.card ≠ D.card := fun h => hVT (mem_filter.mpr ⟨hVG,h⟩)
    have h₁ := hmin V hVG
    have h₂ := hmax V hVG
    exact mem_singleton.mpr (eq_of_subset_of_card_le (hsub V hVG) (by omega))
  have hst : (G \ T).card + T.card = G.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _ : T ⊆ G)
  have hb := card_le_card hsub'
  rw [card_singleton] at hb
  by_cases hEq : D.card = S.card
  · have hg : G ⊆ T := by
      intro V hV
      exact mem_filter.mpr ⟨hV, by have := hmin V hV; have := hmax V hV; omega⟩
    have hg' : G.card ≤ T.card := card_le_card hg
    omega
  · omega

#print axioms omission_card_ge_lines
#print axioms minimum_omissions_unique
#print axioms few_avoider_omission_budget

end Erdos272.Nonstarred
