import Nonstarred.NearStarLean.LineWindows
import Nonstarred.NearStarLean.Geometry

namespace Erdos272.Nonstarred

open Finset

def goodWindowPair (c d : ℕ) : Finset ℕ := {c-2*d,c-d}

private theorem goodWindowTriple_ap {c d : ℕ} (hd : 0 < d) (hc : 2*d ≤ c) :
    NonemptyAP (insert c (goodWindowPair c d)) := by
  refine ⟨c-2*d,d,3,hd,by decide,?_⟩
  intro x
  simp only [goodWindowPair,mem_insert,mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨2,by decide,by omega⟩
    · exact ⟨0,by decide,by omega⟩
    · exact ⟨1,by decide,by omega⟩
  · rintro ⟨i,hi,rfl⟩
    interval_cases i <;> omega

theorem positive_window_good_charges {n c z : ℕ} {F : Finset (Finset ℕ)} {K : Finset ℕ}
    (hF : Admissible n F) (hcz : c < z)
    (hG : 3 ≤ (F.filter fun B => c ∉ B).card)
    (hcore : ∀ B ∈ F, c ∉ B → z ∈ B)
    (hinterval : ∀ A ∈ F, c ∉ A → ∀ B ∈ F, c ∉ B → A ≠ B → ∃ a b, A ∩ B = Icc a b)
    (hK : ∀ d ∈ K, 0 < d ∧ centeredFive c d ∈ F) :
    let Q := K.image (goodWindowPair c)
    Q.card = K.card ∧ Q ⊆ (noncentralGround n c).powersetCard 2 ∧
      ∀ S ∈ Q, NonemptyAP (insert c S) ∧ insert c S ∉ F := by
  classical
  have hlo (d : ℕ) (hd : d ∈ K) : 1 ≤ c-2*d :=
    (hF.1.1.1 _ (hK d hd).2 _ (by simp [centeredFive])).1
  have hbnd (d : ℕ) (hd : d ∈ K) : c-d ≤ n :=
    (hF.1.1.1 _ (hK d hd).2 _ (by simp [centeredFive])).2
  have hinj : Set.InjOn (goodWindowPair c) (↑K : Set ℕ) := by
    intro d hd e he h
    have hdl := hlo d hd
    have hel := hlo e he
    have hdm := (hK d hd).1
    have hem := (hK e he).1
    change ({c-2*d,c-d} : Finset ℕ) = {c-2*e,c-e} at h
    have h₁ : c-d ∈ ({c-2*e,c-e} : Finset ℕ) :=
      h ▸ mem_insert_of_mem (mem_singleton_self _)
    have h₂ : c-e ∈ ({c-2*d,c-d} : Finset ℕ) :=
      h.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert,mem_singleton] at h₁ h₂
    omega
  refine ⟨card_image_of_injOn hinj, ?_, ?_⟩
  · intro S hS
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hS
    have hpos := (hK d hd).1
    have hh := hlo d hd
    have hn := hbnd d hd
    apply mem_powersetCard.mpr
    refine ⟨?_, card_pair (by omega)⟩
    intro x hx
    simp only [goodWindowPair,mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl <;>
      exact mem_erase.mpr ⟨by omega,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  · intro S hS
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hS
    have hpos := (hK d hd).1
    have hh := hlo d hd
    refine ⟨goodWindowTriple_ap hpos (by omega),?_⟩
    obtain ⟨B,hB,hu,hv⟩ := avoider_misses_two_points_below_center hcz
      (show c-2*d<c by omega) (show c-d<c by omega) hG
      (fun _ h => (mem_filter.mp h).2)
      (fun B h => hcore B (mem_filter.mp h).1 (mem_filter.mp h).2)
      (fun A hA B hB' hne => hinterval A (mem_filter.mp hA).1 (mem_filter.mp hA).2
        B (mem_filter.mp hB').1 (mem_filter.mp hB').2 hne)
    obtain ⟨hBF,hBc⟩ := mem_filter.mp hB
    exact forbidden_root_triple_of_disjoint hF hBF hBc (by simp [goodWindowPair,hu,hv])

#print axioms positive_window_good_charges

end Erdos272.Nonstarred
