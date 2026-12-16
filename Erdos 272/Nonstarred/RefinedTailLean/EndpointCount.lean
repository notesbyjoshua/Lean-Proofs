import Nonstarred.NearStarLean.RootedBudget
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace Erdos272.Nonstarred

open Finset
open scoped BigOperators

def APWithStep (A : Finset ℕ) (d : ℕ) : Prop :=
  ∃ a k : ℕ, 0 < k ∧ ∀ x, x ∈ A ↔ ∃ i < k, x = a+i*d

private theorem apWithStep_card {A : Finset ℕ} {d a k : ℕ} (hd : 0 < d)
    (hA : ∀ x, x ∈ A ↔ ∃ i < k, x = a+i*d) :
    A.card = k := by
  have he : (range k).image (fun i => a+i*d) = A := by
    ext x
    simp only [hA,mem_image,mem_range]
    exact exists_congr fun _ => and_congr_right fun _ => eq_comm
  rw [← he,card_image_of_injective,card_range]
  intro i j hij
  exact (Nat.mul_left_inj hd.ne').mp (Nat.add_left_cancel hij)

theorem large_progression_step_bound {n d : ℕ} {A : Finset ℕ}
    (hn : 145 ≤ n) (hd : 0 < d) (hA : A ⊆ Icc 1 n) (hAP : APWithStep A d)
    (hsize : n < 12*A.card) : d ≤ 12 := by
  obtain ⟨a,k,hk,hap⟩ := hAP
  have hlo := (mem_Icc.mp (hA ((hap a).mpr ⟨0,hk,by simp⟩))).1
  have hhi := (mem_Icc.mp (hA ((hap _).mpr ⟨k-1,by omega,rfl⟩))).2
  rw [apWithStep_card hd hap] at hsize
  by_contra! h
  have hm := Nat.mul_le_mul_left (k-1) (show 13 ≤ d by omega)
  omega

theorem residue_interval_card {d a b r : ℕ} :
    ((Icc a b).filter fun x => x % d = r).card ≤ (b-a)/d+1 := by
  have h := card_le_card_of_injOn (fun x => (x-a)/d)
    (s := (Icc a b).filter fun x => x % d = r) (t := range ((b-a)/d+1)) (by
      intro x hx
      obtain ⟨hx,_⟩ := mem_filter.mp hx
      change (x-a)/d ∈ range ((b-a)/d+1)
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (Nat.sub_le_sub_right (mem_Icc.mp hx).2 a)))) (by
      intro x hx y hy he
      obtain ⟨hx,hxr⟩ := mem_filter.mp hx
      obtain ⟨hy,hyr⟩ := mem_filter.mp hy
      have hax := (mem_Icc.mp hx).1
      have hay := (mem_Icc.mp hy).1
      change (x-a)/d = (y-a)/d at he
      have hxy : (x-a)%d = (y-a)%d := by
        apply Nat.ModEq.add_left_cancel' a
        show (a+(x-a))%d = (a+(y-a))%d
        rw [Nat.add_sub_of_le hax,Nat.add_sub_of_le hay,hxr,hyr]
      have h₁ := Nat.mod_add_div (x-a) d
      have h₂ := Nat.mod_add_div (y-a) d
      rw [he,hxy] at h₁
      omega)
  simpa using h

theorem fixed_step_endpoint_rectangle {n d a b u v : ℕ} {F S : Finset (Finset ℕ)}
    (hF : Admissible n F) (hSF : S ⊆ F) (hd : 0 < d)
    (hsteps : ∀ A ∈ S, ∃ start k : ℕ, 0 < k ∧
      start ∈ Icc a b ∧ start+(k-1)*d ∈ Icc u v ∧
      ∀ x, x ∈ A ↔ ∃ i < k, x = start+i*d) :
    S.card ≤ ((b-a)/d+1)*((v-u)/d+1) := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨B,hB⟩ := hS
    have hex : ∀ A : Finset ℕ, ∃ s k : ℕ, A ∈ S →
        0 < k ∧ s ∈ Icc a b ∧ s+(k-1)*d ∈ Icc u v ∧
        ∀ x, x ∈ A ↔ ∃ i < k, x = s+i*d := by
      intro A
      by_cases hA : A ∈ S
      · obtain ⟨s,k,h⟩ := hsteps A hA
        exact ⟨s,k,fun _ => h⟩
      · exact ⟨0,0,fun h => (hA h).elim⟩
    choose start len hdata using hex
    let r := start B % d
    have hm (A : Finset ℕ) (hA : A ∈ S) : start A % d = r := by
      by_cases he : A = B
      · simp [he,r]
      obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr
        (nonemptyAP_ne_empty (hF.1.1.2 A (hSF hA) B (hSF hB) he))
      obtain ⟨i,_,hxA⟩ := ((hdata A hA).2.2.2 x).mp (mem_inter.mp hx).1
      obtain ⟨j,_,hxB⟩ := ((hdata B hB).2.2.2 x).mp (mem_inter.mp hx).2
      have he' := congrArg (fun x : ℕ => x % d) (hxA.symm.trans hxB)
      simpa [Nat.add_mod,r] using he'
    let L := (Icc a b).filter fun x => x % d = r
    let R := (Icc u v).filter fun x => x % d = r
    have h := card_le_card_of_injOn (fun A => (start A,start A+(len A-1)*d))
      (s := S) (t := L ×ˢ R) (by
        intro A hA
        obtain ⟨hk,hs,ht,_⟩ := hdata A hA
        exact mem_product.mpr ⟨mem_filter.mpr ⟨hs,hm A hA⟩,mem_filter.mpr ⟨ht,by
          rw [Nat.add_mod]
          simpa using hm A hA⟩⟩) (by
        intro A hA C hC he
        have hh₁ := congrArg Prod.fst he
        have hh₂ := congrArg Prod.snd he
        change start A = start C at hh₁
        change start A+(len A-1)*d = start C+(len C-1)*d at hh₂
        have hmul : (len A-1)*d = (len C-1)*d := by omega
        have hlen := (Nat.mul_left_inj hd.ne').mp hmul
        have hkA := (hdata A hA).1
        have hkC := (hdata C hC).1
        have he' : len A = len C := by omega
        ext x
        rw [(hdata A hA).2.2.2,(hdata C hC).2.2.2,hh₁,he'])
    rw [card_product] at h
    exact h.trans (Nat.mul_le_mul residue_interval_card residue_interval_card)
  · simp [not_nonempty_iff_eq_empty.mp hS]


def endpointRep (A : Finset ℕ) (d a b u v : ℕ) : Prop :=
  ∃ start k : ℕ, 0 < k ∧ start ∈ Icc a b ∧ start+(k-1)*d ∈ Icc u v ∧
    ∀ x, x ∈ A ↔ ∃ i < k, x = start+i*d

theorem twelve_step_endpoint_count {n a b u v : ℕ} {F S : Finset (Finset ℕ)}
    (hF : Admissible n F) (hSF : S ⊆ F)
    (hRep : ∀ A ∈ S, ∃ d ∈ Icc 1 12, endpointRep A d a b u v) :
    (S.card : ℝ) ≤ (1565/1000 : ℝ)*(b-a : ℕ)*(v-u : ℕ) +
      (3104/1000 : ℝ)*((b-a : ℕ)+(v-u : ℕ))+12 := by
  classical
  let K := Icc (1 : ℕ) 12
  let G := fun d => S.filter fun A => endpointRep A d a b u v
  have hcover : S ⊆ K.biUnion G := by
    intro A hA
    obtain ⟨d,hd,h⟩ := hRep A hA
    exact mem_biUnion.mpr ⟨d,hd,mem_filter.mpr ⟨hA,h⟩⟩
  have h := (card_le_card hcover).trans (card_biUnion_le)
  have hc : (S.card : ℝ) ≤ ∑ d ∈ K, ((G d).card : ℝ) := by exact_mod_cast h
  let L : ℝ := (b-a : ℕ)
  let R : ℝ := (v-u : ℕ)
  have hLR : 0 ≤ L*R := by dsimp [L,R]; positivity
  have hsum : (∑ d ∈ K, ((G d).card : ℝ)) ≤
      ∑ d ∈ K, (L*R*(1/(d : ℝ)^2) + (L+R)*(1/(d : ℝ)) + 1) := by
    apply sum_le_sum
    intro d hd
    have hp : 0 < (d : ℝ) := by exact_mod_cast (mem_Icc.mp hd).1
    have hcount := fixed_step_endpoint_rectangle (a := a) (b := b) (u := u) (v := v)
      (S := G d) hF (fun A hA => hSF (mem_filter.mp hA).1)
      (show 0 < d from (mem_Icc.mp hd).1) (fun A hA => (mem_filter.mp hA).2)
    have hcount' : ((G d).card : ℝ) ≤
        (((b-a)/d+1 : ℕ) : ℝ)*(((v-u)/d+1 : ℕ) : ℝ) := by
      exact_mod_cast hcount
    have hdiv (x : ℕ) : ((x/d : ℕ) : ℝ) ≤ (x : ℝ)/d := by
      apply (le_div_iff₀ hp).2
      exact_mod_cast Nat.div_mul_le_self x d
    have h₁ : (((b-a)/d+1 : ℕ) : ℝ) ≤ L/d+1 := by
      rw [Nat.cast_add,Nat.cast_one]
      exact add_le_add_right (hdiv _) _
    have h₂ : (((v-u)/d+1 : ℕ) : ℝ) ≤ R/d+1 := by
      rw [Nat.cast_add,Nat.cast_one]
      exact add_le_add_right (hdiv _) _
    refine hcount'.trans ((mul_le_mul h₁ h₂ (by positivity) (by dsimp [L]; positivity)).trans ?_)
    apply le_of_eq
    ring
  have ku : (∑ d ∈ K, (1/(d : ℚ)^2)) ≤ (1565/1000 : ℚ) := by decide +kernel
  have kv : (∑ d ∈ K, (1/(d : ℚ))) ≤ (3104/1000 : ℚ) := by decide +kernel
  have ku' := (Rat.cast_le (K := ℝ)).2 ku
  have kv' := (Rat.cast_le (K := ℝ)).2 kv
  push_cast [Rat.cast_sum] at ku' kv'
  have hku := mul_le_mul_of_nonneg_left ku' hLR
  have hkv := mul_le_mul_of_nonneg_left kv' (by dsimp [L,R]; positivity : 0 ≤ L+R)
  have hk : K.card = 12 := by decide
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one,hk] at hsum
  change (S.card : ℝ) ≤ (1565/1000)*L*R+(3104/1000)*(L+R)+12
  nlinarith only [hc,hsum,hku,hkv]

theorem large_avoiding_ap_endpoint_count {n c a b u v : ℕ} {F S : Finset (Finset ℕ)}
    (hn : 145 ≤ n) (hF : Admissible n F) (hSF : S ⊆ F)
    (hlarge : ∀ A ∈ F, c ∉ A → (n : ℝ)/12 < (A.card : ℝ))
    (hS : ∀ A ∈ S, c ∉ A ∧ NonemptyAP A)
    (hmin : ∀ A ∈ S, ∀ x ∈ A, (∀ y ∈ A, x ≤ y) → x ∈ Icc a b)
    (hmax : ∀ A ∈ S, ∀ x ∈ A, (∀ y ∈ A, y ≤ x) → x ∈ Icc u v) :
    (S.card : ℝ) ≤ (1565/1000 : ℝ)*(b-a : ℕ)*(v-u : ℕ) +
      (3104/1000 : ℝ)*((b-a : ℕ)+(v-u : ℕ))+12 := by
  apply twelve_step_endpoint_count hF hSF
  intro A hA
  obtain ⟨hc,start,d,k,hd,hk,hrep⟩ := hS A hA
  have hsize : n < 12*A.card := by
    have h := hlarge A (hSF hA) hc
    exact_mod_cast (show (n : ℝ) < 12*(A.card : ℝ) by linarith)
  have hsub : A ⊆ Icc 1 n := fun x hx => mem_Icc.mpr (hF.1.1.1 A (hSF hA) x hx)
  have hdmax := large_progression_step_bound hn hd hsub ⟨start,k,hk,hrep⟩ hsize
  refine ⟨d,mem_Icc.mpr ⟨hd,hdmax⟩,start,k,hk,?_,?_,hrep⟩
  · refine hmin A hA start ((hrep _).mpr ⟨0,hk,by simp⟩) ?_
    intro y hy
    obtain ⟨i,_,rfl⟩ := (hrep _).mp hy
    exact Nat.le_add_right _ _
  · refine hmax A hA _ ((hrep _).mpr ⟨k-1,by omega,rfl⟩) ?_
    intro y hy
    obtain ⟨i,hi,rfl⟩ := (hrep _).mp hy
    exact Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega)) _

#print axioms large_avoiding_ap_endpoint_count
#print axioms twelve_step_endpoint_count
#print axioms large_progression_step_bound
#print axioms fixed_step_endpoint_rectangle

end Erdos272.Nonstarred
