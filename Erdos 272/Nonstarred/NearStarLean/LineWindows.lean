import Nonstarred.NearStarLean.ThickSupply
import Nonstarred.NearStarLean.WindowOmissions
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Erdos272.Nonstarred

open Finset
open scoped BigOperators

def scaledRootedInterval (c d : ℕ) (p : ℕ × ℕ) : Finset ℕ :=
  (range (p.1+p.2+1)).image fun i => c-p.1*d+i*d

theorem scaledRootedInterval_five {c d : ℕ} (hc : 2*d ≤ c) :
    scaledRootedInterval c d (2,2) = centeredFive c d := by
  ext x
  simp only [scaledRootedInterval, centeredFive, mem_image, mem_range, mem_insert,
    mem_singleton, Prod.fst,Prod.snd]
  constructor
  · rintro ⟨i, hi, rfl⟩
    interval_cases i <;> omega
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0,by decide,by omega⟩
    · exact ⟨1,by decide,by omega⟩
    · exact ⟨2,by decide,by omega⟩
    · exact ⟨3,by decide,by omega⟩
    · exact ⟨4,by decide,by omega⟩


theorem scaledRootedInterval_of_AP_card {A : Finset ℕ} {c k : ℕ}
    (hA : NonemptyAP A) (hc : c ∈ A) (hcard : k+1 ≤ A.card) :
    ∃ d > 0, ∃ p : ℕ × ℕ, k ≤ p.1+p.2 ∧
      p.1*d ≤ c ∧ A = scaledRootedInterval c d p := by
  obtain ⟨a,d,t,hd,ht,hap⟩ := hA
  obtain ⟨i,hi,hcx⟩ := (hap c).mp hc
  have hA' : A = (range t).image (fun j => a+j*d) := by
    ext x
    simp only [hap,mem_image,mem_range]
    exact exists_congr fun _ => and_congr_right fun _ => eq_comm
  have hcard' : A.card ≤ t := by
    rw [hA']
    exact card_image_le.trans_eq (card_range _)
  refine ⟨d,hd,(i,t-1-i),by omega,show i*d ≤ c by omega,?_⟩
  rw [hA']
  have he : i+(t-1-i)+1 = t := by omega
  have hb : c-i*d = a := by omega
  simp [scaledRootedInterval,he,hb]

theorem scaledRootedInterval_of_AP {A : Finset ℕ} {c : ℕ}
    (hA : NonemptyAP A) (hc : c ∈ A) (hcard : 4 ≤ A.card) :
    ∃ d > 0, ∃ p : ℕ × ℕ, 3 ≤ p.1+p.2 ∧
      p.1*d ≤ c ∧ A = scaledRootedInterval c d p :=
  scaledRootedInterval_of_AP_card hA hc hcard

theorem positive_line_centeredFive {c d : ℕ} {F : Finset (Finset ℕ)}
    {D : Finset (ℕ × ℕ)} {P : Finset (ℤ × ℤ)}
    (hsize : ∀ p ∈ D, 3 ≤ p.1+p.2)
    (hreal : ∀ p ∈ D, p.1*d ≤ c ∧ scaledRootedInterval c d p ∈ F)
    (hcover : lineCovers D P) (hpos : P.card < D.card) :
    centeredFive c d ∈ F := by
  obtain ⟨_,_,hW⟩ := positive_line_windows hsize hcover hpos
  obtain ⟨hc,hm⟩ := hreal (2,2) hW
  exact scaledRootedInterval_five hc ▸ hm

theorem line_catalogue_budget {K : Finset ℕ}
    (D : ℕ → Finset (ℕ × ℕ)) (P : ℕ → Finset (ℤ × ℤ))
    (reserve : ℕ → ℕ)
    (hsize : ∀ d ∈ K, ∀ p ∈ D d, 3 ≤ p.1+p.2)
    (hcover : ∀ d ∈ K, lineCovers (D d) (P d))
    (hreserve : ∀ d ∈ K, 0 < reserve d → (D d).card+reserve d ≤ (P d).card) :
    (∑ d ∈ K, (D d).card) + (∑ d ∈ K, reserve d) ≤
      (∑ d ∈ K, (P d).card) + (K.filter fun d => (P d).card < (D d).card).card := by
  have h : ∀ d ∈ K, (D d).card+reserve d ≤
      (P d).card + (if (P d).card < (D d).card then 1 else 0) := by
    intro d hd
    by_cases hq : 0 < reserve d
    · exact (hreserve d hd hq).trans (Nat.le_add_right _ _)
    · have hz : reserve d = 0 := by omega
      have hdef := line_defect_one (hsize d hd) (hcover d hd)
      by_cases hpos : (P d).card < (D d).card <;> simp [hz,hpos] <;> omega
  have hs := sum_le_sum h
  rw [sum_add_distrib, sum_add_distrib] at hs
  have hindicator : (∑ d ∈ K, if (P d).card < (D d).card then 1 else 0) =
      (K.filter fun d => (P d).card < (D d).card).card := by
    rw [← sum_filter]
    simp
  simpa [hindicator] using hs

theorem few_avoider_bound_from_line_catalogues {n c : ℕ}
    {F : Finset (Finset ℕ)} {K : Finset ℕ} {Q : Finset (Finset ℕ)}
    (D : ℕ → Finset (ℕ × ℕ)) (P : ℕ → Finset (ℤ × ℤ)) (privateCount : ℕ)
    (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hK : ∀ d ∈ K, 0 < d) (hfew : (F.filter fun B => c ∉ B).card ≤ 3)
    (hsize : ∀ d ∈ K, ∀ p ∈ D d, 3 ≤ p.1+p.2)
    (hreal : ∀ d ∈ K, ∀ p ∈ D d, p.1*d ≤ c ∧ scaledRootedInterval c d p ∈ F)
    (hcover : ∀ d ∈ K, lineCovers (D d) (P d))
    (hslots : Q ⊆ (noncentralGround n c).powersetCard 2)
    (hforbid : ∀ S ∈ Q, insert c S ∉ F)
    (hDemand : (rootedLarge F c).card ≤ privateCount + ∑ d ∈ K, (D d).card)
    (hSupply : privateCount + ∑ d ∈ K, (P d).card ≤ Q.card) :
    F.card ≤ n.choose 2+1 := by
  let G := K.filter fun d => (P d).card < (D d).card
  have hb := line_catalogue_budget D P (fun _ => 0) hsize hcover (by simp)
  have hcount : (∑ d ∈ K, (D d).card) ≤ (∑ d ∈ K, (P d).card) + G.card := by
    simpa [G] using hb
  have hg : ∀ d ∈ G, 0 < d ∧ centeredFive c d ∈ F := by
    intro d hd
    obtain ⟨hm,hp⟩ := mem_filter.mp hd
    exact ⟨hK d hm,positive_line_centeredFive (hsize d hm) (hreal d hm) (hcover d hm) hp⟩
  apply few_avoider_cardinality_from_windows hF hg hfew
  apply rooted_pair_budget hF hc hslots hforbid
  omega

#print axioms scaledRootedInterval_of_AP
#print axioms scaledRootedInterval_five
#print axioms line_catalogue_budget
#print axioms few_avoider_bound_from_line_catalogues

end Erdos272.Nonstarred
