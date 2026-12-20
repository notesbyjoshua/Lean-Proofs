import Nonstarred.Cutoff820.AllOrders.MiddlePrice
import Nonstarred.Cutoff820.AllOrders.StockLengths

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset Primitive
open scoped Classical

variable {n c Z s d t K : ℕ} {F S : Finset (Finset ℕ)} {W : Finset ℕ} {odd : Bool}

noncomputable def rightArea (n c Z s d : ℕ) :=
  stockArea ((Z:ℝ)/d) ((↑(n-c-Z : ℕ):ℝ)/d+1) s

noncomputable def freeArea (n s d : ℕ) :=
  let H := (↑(n-1 : ℕ):ℝ)/(2*d)+1
  stockArea H H s

noncomputable def offArea (n c Z s d : ℕ) (odd : Bool) :=
  max (rightArea n c Z s d) (if d = 2 ∧ odd = false then 0 else freeArea n s d)

noncomputable def Zstock (n c Z s : ℕ) (odd : Bool) :=
  ∑ d ∈ Icc 2 ((n-1)/(s-1)), offArea n c Z s d odd

theorem off_area_bound (hn : 1 ≤ n) (hF : Admissible n F) (hp : Pivot F (c+Z))
    (hz : c+Z ≤ n) (hs : 1 ≤ s) (hd : 0 < d)
    (hSF : S ⊆ F) (hS : ∀ A ∈ S, c ∉ A ∧ s ≤ A.card ∧ APWithStep A d)
    (hodd : (∃ T ∈ F, ∀ x ∈ T, ¬ 2 ∣ gapSize c x) → odd = true) :
    (S.card:ℝ) ≤ offArea n c Z s d odd := by
  unfold offArea
  split
  · next h =>
    refine le_max_of_le_left (real_aligned_stock hs hd hF hSF ?_ (fun _ h => hp _ (hSF h)) hz)
    intro A ha
    obtain ⟨ho,hl,he⟩ := hS A ha
    refine ⟨ho,hl,he,center_residue hF (hSF ha) he (Or.inr ⟨h.1,?_⟩)⟩
    intro h'
    have := hodd h'
    simp [h.2] at this
  · exact le_max_of_le_right (real_balanced_stock hn hs hd hF hSF (fun A ha => (hS A ha).2))

theorem spaced_sum (hn : 1 ≤ n) (hF : Admissible n F) (hp : Pivot F (c+Z))
    (hz : c+Z ≤ n) (hs : 2 ≤ s) (hmin : ∀ A ∈ F, c ∉ A → s ≤ A.card)
    (hodd : (∃ T ∈ F, ∀ x ∈ T, ¬ 2 ∣ gapSize c x) → odd = true) :
    ((spacedOff F c).card:ℝ) ≤ Zstock n c Z s odd := by
  let D := Icc 2 ((n-1)/(s-1))
  let G := fun d => (spacedOff F c).filter (fun A => APWithStep A d)
  have sub : spacedOff F c ⊆ D.biUnion G := by
    intro A ha
    obtain ⟨d,h₁,h₂,he⟩ := spaced_step hF hmin ha
    rw [Nat.mul_comm] at h₂
    exact mem_biUnion.mpr ⟨d,mem_Icc.mpr ⟨h₁,(Nat.le_div_iff_mul_le (by omega)).mpr h₂⟩,
      mem_filter.mpr ⟨ha,he⟩⟩
  have h : ((spacedOff F c).card:ℝ) ≤ ∑ d ∈ D, ((G d).card:ℝ) := by
    exact_mod_cast ((card_le_card sub).trans card_biUnion_le)
  apply h.trans
  refine sum_le_sum fun d hd => ?_
  have hl := (mem_Icc.mp hd).1
  refine off_area_bound hn hF hp hz (by omega) (by omega)
    ((filter_subset _ _).trans (filter_subset _ _)) ?_ hodd
  intro A ha
  obtain ⟨ha,he⟩ := mem_filter.mp ha
  obtain ⟨ha,ho,_⟩ := mem_filter.mp ha
  exact ⟨ho,hmin A ha ho,he⟩

/-- A simultaneous second estimate for the nine columns. Only the applicability
of the discount and the chosen parity branch are needed as numerical inputs. -/
theorem second_estimate (hn : 820 ≤ n) (hF : Admissible n F)
    (hp : Pivot F (c+Z)) (hz : c+Z ≤ n) (hc : c ∈ shortCore n F 3)
    (hd : n-1 < (shortRows F).card) (hw : W ∈ F) (ho : c ∉ W)
    (hmin : ∀ A ∈ F, c ∉ A → W.card ≤ A.card)
    (hodd : odd = true ↔ ∃ T ∈ F, ∀ x ∈ T, ¬ 2 ∣ gapSize c x)
    (ha : pitchAvailable (n-1) Z t K) :
    (↑(1600*F.card + 1600*(c-1) + 8*t*(n-1-W.card)^2 +
      (if odd then (100-2*t)*(2*(n-1)^2) else 0) : ℕ) : ℝ) ≤
      ↑(1600*(n.choose 2+1) + 1600*(3*n-5) +
      16*K*(n-1) + 16*t*(3*(n-1)/4) + 4*t*(2*(n-1)+loss4 n c Z W.card) +
      (if odd then (100-2*t)*((n-c)^2+16*(n-1)) else 0) : ℕ) +
      1600*Zstock n c Z W.card odd := by
  have h := (Nat.cast_le (α := ℝ)).mpr (geometric_menu hn hF hp hz hc hd hw ho hmin odd hodd.mp ha)
  have he := spaced_sum (by omega : 1 ≤ n) hF hp hz (row_min hF W hw) hmin hodd.mpr
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h ⊢
  linarith only [h,he]

#print axioms spaced_sum
#print axioms second_estimate
end Erdos272.Nonstarred.Cutoff820.AllOrders
