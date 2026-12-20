import Nonstarred.Cutoff820.AllOrders.DensePrice
namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

variable {n c d s : ℕ} {F S : Finset (Finset ℕ)}

/-- Intersection fixes the residue of every starting site at a given pitch. -/
theorem fixed_stock (hF : Admissible n F) (hS : S ⊆ F) (hd : 0 < d)
    (hstep : ∀ A ∈ S, s ≤ A.card ∧ APWithStep A d) :
    2*S.card ≤ ((n-1)/d+3-s)^2 := by
  have rep (A : Finset ℕ) : ∃ a k : ℕ, A ∈ S → 1 ≤ a ∧ s ≤ k ∧
      (a-1)/d+k ≤ (n-1)/d+1 ∧ ∀ t, t ∈ A ↔ ∃ i < k, t = a+i*d := by
    by_cases ha : A ∈ S
    · obtain ⟨hs,a,k,hk,h⟩ := hstep A ha
      have he : A = (range k).image (fun i => a+i*d) := by
        ext t
        simp only [h,mem_image,mem_range]
        exact exists_congr fun _ => and_congr_right fun _ => eq_comm
      have hx := (hF.1.1.1 _ (hS ha) _ ((h _).mpr ⟨0,hk,rfl⟩)).1
      have hy := (hF.1.1.1 _ (hS ha) _ ((h _).mpr ⟨k-1,by omega,rfl⟩)).2
      have hl : s ≤ k := hs.trans (by rw [he]; exact card_image_le.trans_eq (card_range k))
      have hdiv : (a-1)/d+(k-1) ≤ (n-1)/d := by
        apply (Nat.le_div_iff_mul_le hd).mpr
        rw [Nat.add_mul]
        have := Nat.div_mul_le_self (a-1) d
        omega
      exact ⟨a,k,fun _ => ⟨by omega,hl,by omega,h⟩⟩
    · exact ⟨0,0,fun h => (ha h).elim⟩
  choose a k hr using rep
  let u := fun A => (a A-1)/d
  let v := fun A => u A+(k A-s)+1
  let b := (n-1)/d+3-s
  have hS' : S.card ≤ ((range b).powersetCard 2).card := by
    apply card_le_card_of_injOn (fun A => ({u A,v A} : Finset ℕ))
    · intro A ha
      obtain ⟨h₁,h₂,h₃,_⟩ := hr A ha
      have hv : u A < v A := by unfold v; omega
      refine mem_powersetCard.mpr ⟨?_,card_pair hv.ne⟩
      simp only [insert_subset_iff,singleton_subset_iff,mem_range]
      unfold v u b
      omega
    · intro A ha B hb eq
      change ({u A,v A} : Finset ℕ) = {u B,v B} at eq
      have h₁ : u A ∈ ({u B,v B} : Finset ℕ) := by rw [← eq]; simp
      have h₂ : u B ∈ ({u A,v A} : Finset ℕ) := by rw [eq]; simp
      have h₃ : v A ∈ ({u B,v B} : Finset ℕ) := by rw [← eq]; simp
      simp only [mem_insert,mem_singleton] at h₁ h₂ h₃
      obtain ⟨hx,hsx,_,hrx⟩ := hr A ha
      obtain ⟨hy,hsy,_,hry⟩ := hr B hb
      obtain ⟨t,ht⟩ := admissible_members_meet hF (hS ha) (hS hb)
      obtain ⟨i,_,hei⟩ := (hrx t).mp (mem_inter.mp ht).1
      obtain ⟨j,_,hej⟩ := (hry t).mp (mem_inter.mp ht).2
      unfold v u at h₁ h₂ h₃
      have hdv : (a A-1)/d = (a B-1)/d := by omega
      have hmod : (a A-1)%d = (a B-1)%d := by
        have he : a A-1+i*d = a B-1+j*d := by omega
        simpa only [Nat.add_mul_mod_self_right] using congrArg (fun y => y%d) he
      have h₄ := Nat.mod_add_div (a A-1) d
      rw [hdv,hmod] at h₄
      have h₅ := Nat.mod_add_div (a B-1) d
      have hea : a A = a B := by omega
      have hek : k A = k B := by omega
      ext x
      rw [hrx,hry,hea,hek]
  rw [card_powersetCard,card_range] at hS'
  have aux (m : ℕ) : 2*m.choose 2 + m = m^2 := by
    induction m with
    | zero => decide
    | succ m ih =>
      rw [Nat.choose_succ_succ' m 1,Nat.choose_one_right,show (1:ℕ)+1 = 2 from rfl]
      nlinarith
  change 2*S.card ≤ b^2
  have := aux b
  omega

theorem spaced_step (hF : Admissible n F) (hmin : ∀ A ∈ F, c ∉ A → s ≤ A.card)
    {A : Finset ℕ} (ha : A ∈ spacedOff F c) :
    ∃ d, 2 ≤ d ∧ (s-1)*d ≤ n-1 ∧ APWithStep A d := by
  obtain ⟨ha,hc,⟨a,d,k,hd,hk,h⟩,hi⟩ := mem_filter.mp ha
  have he : A = (range k).image (fun i => a+i*d) := by
    ext t
    simp only [h,mem_image,mem_range]
    exact exists_congr fun _ => and_congr_right fun _ => eq_comm
  have hl : s ≤ k := (hmin _ ha hc).trans (by rw [he]; exact card_image_le.trans_eq (card_range k))
  have hx := (hF.1.1.1 _ ha _ ((h _).mpr ⟨0,hk,rfl⟩)).1
  have hy := (hF.1.1.1 _ ha _ ((h _).mpr ⟨k-1,by omega,rfl⟩)).2
  refine ⟨d,?_,?_,a,k,hk,h⟩
  · by_contra! hne
    have hd' : d = 1 := by omega
    subst d
    apply hi
    refine ⟨a,a+(k-1),?_⟩
    ext t
    rw [mem_Icc,h]
    constructor
    · intro ht
      exact ⟨t-a,by omega,by omega⟩
    · rintro ⟨j,hj,rfl⟩
      omega
  · have := Nat.mul_le_mul_right d (Nat.sub_le_sub_right hl 1)
    omega

theorem two_three_stock (hn : 820 ≤ n) (hF : Admissible n F)
    (hs : 7*(n-1) ≤ 25*s) (hmin : ∀ A ∈ F, c ∉ A → s ≤ A.card) :
    2*(spacedOff F c).card ≤ ((n-1)/2+3-s)^2 + ((n-1)/3+3-s)^2 := by
  let S := fun d => (spacedOff F c).filter (fun A => APWithStep A d)
  have bound (d : ℕ) (hd : 0 < d) : 2*(S d).card ≤ ((n-1)/d+3-s)^2 := by
    refine fixed_stock hF ((filter_subset _ _).trans (filter_subset _ _)) hd ?_
    intro A ha
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    obtain ⟨ha,hc,_⟩ := mem_filter.mp ha
    exact ⟨hmin A ha hc,he⟩
  have sub : spacedOff F c ⊆ S 2 ∪ S 3 := by
    intro A ha
    obtain ⟨d,hl,hu,hap⟩ := spaced_step hF hmin ha
    have h : d < 4 := by
      by_contra! h
      have := Nat.mul_le_mul_left (s-1) h
      omega
    rcases (show d = 2 ∨ d = 3 by omega) with rfl|rfl
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,hap⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨ha,hap⟩)
  have h := (card_le_card sub).trans (card_union_le _ _)
  have := bound 2 (by decide)
  have := bound 3 (by decide)
  omega

#print axioms fixed_stock
#print axioms two_three_stock
end Erdos272.Nonstarred.Cutoff820.AllOrders
