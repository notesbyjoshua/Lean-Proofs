import Nonstarred.Cutoff820.AllOrders.Deficiencies
import Nonstarred.Cutoff820.AllOrders.PitchSum

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

def pairStep (c : ℕ) (e : Finset ℕ) := e.gcd (fun x => (c-x)+(x-c))

def Eligible (n c : ℕ) (F : Finset (Finset ℕ)) (d : ℕ) (e : Finset ℕ) :=
  e ∈ (noncentralGround n c).powersetCard 2 ∧ pairStep c e = d ∧
  ¬ NonemptyAP (insert c e) ∧ ∃ A ∈ F, NonemptyAP A ∧ insert c e ⊆ A

variable {n c N H : ℕ} {F C : Finset (Finset ℕ)} {D : ℕ → Finset (Finset ℕ)}

theorem pitch_packing (hF : Admissible n F)
    (hd : ∀ d ∈ Icc 1 N, ∀ e ∈ D d, Eligible n c F d e) :
    (∑ d ∈ Icc 1 N, (D d).card) ≤ (coveredPairs n c F).card := by
  rw [← card_sigma]
  apply card_le_card_of_injOn (fun p : Σ _ : ℕ, Finset ℕ => p.2)
  · rintro ⟨d,e⟩ hp
    obtain ⟨a,b⟩ := mem_sigma.mp hp
    obtain ⟨hs,_,hn,A,ha,hap,hsub⟩ := hd d a e b
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hs,?_⟩,A,ha,hap,hsub⟩
    intro hedge
    have hb : insert c e ∈ F := (mem_filter.mp hedge).2
    have hne : insert c e ≠ A := fun eq => hn (eq.symm ▸ hap)
    have hh := hF.1.1.2 _ hb A ha hne
    rw [inter_eq_left.mpr hsub] at hh
    exact hn hh
  · rintro ⟨d,e⟩ hp ⟨d',e'⟩ hq he
    change e = e' at he
    subst e'
    have a := (hd d (mem_sigma.mp hp).1 e (mem_sigma.mp hp).2).2.1
    have b := (hd d' (mem_sigma.mp hq).1 e (mem_sigma.mp hq).2).2.1
    have eq := a.symm.trans b
    subst d'
    rw [a]

/-- A single budget for the pitch counts and rooted crooked rows. The
per-pitch excess bounds and rounded certificate are explicit inputs. -/
theorem pitch_deficiency_sum (hF : Admissible n F)
    (hC : C ⊆ crookedMembers F) (hs : ∀ A ∈ C, 4 ≤ A.card) (hc : ∀ A ∈ C, c ∈ A)
    (hd : ∀ d ∈ Icc 1 N, ∀ e ∈ D d, Eligible n c F d e)
    {scale K l : ℕ} (G p q : ℕ → ℕ) (hp : Monotone p) (hzero : p 0 = 0)
    (hex : ∀ d ∈ Icc 1 N, 100*G d ≤ l*(D d).card + p (min H (N/d)))
    (hround : ∀ h ∈ Icc 1 H, scale*(p h-p (h-1)) ≤ h*q h)
    (hK : ∑ h ∈ Icc 1 H, q h ≤ K) :
    scale*(100*(∑ d ∈ Icc 1 N, G d) + l*(2*C.card)) ≤
      scale*(l*((missing (noncentralGround n c) (edges F (noncentralGround n c) c)).card +
        (singles C c).card)) + N*K := by
  let E := fun d => 100*G d-l*(D d).card
  have hE (d) (hh : d ∈ Icc 1 N) : E d ≤ p (min H (N/d)) := by
    have := hex d hh
    unfold E
    omega
  have ha := pitch_rounded E p q hp hzero hE hround hK
  have hb := pitch_packing hF hd
  have hx := deficiency_budget hF hC hs hc
  have hsum := sum_le_sum (s := Icc 1 N)
    (fun d _ => show 100*G d ≤ l*(D d).card + E d by unfold E; omega)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hsum
  have hprice := Nat.mul_le_mul_left l ((Nat.add_le_add_left hb (2*C.card)).trans hx)
  rw [Nat.mul_add l (2*C.card)] at hprice
  have htot := Nat.mul_le_mul_left scale (show
      100*(∑ d ∈ Icc 1 N, G d) + l*(2*C.card) ≤
      l*((missing (noncentralGround n c) (edges F (noncentralGround n c) c)).card +
        (singles C c).card) + ∑ d ∈ Icc 1 N, E d by omega)
  rw [Nat.mul_add scale (l*_)] at htot
  exact htot.trans (Nat.add_le_add_left ha _)

#print axioms pitch_deficiency_sum
end Erdos272.Nonstarred.Cutoff820.AllOrders
