import Nonstarred.Cutoff820.AllOrders.TripleDeficit
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset

/-- Pairs encode an interval strictly crossing p, using zero-based arm
indices. The middle point runs strictly between the endpoints. -/
def middleSites (p : ℕ) (e : ℕ × ℕ) := Ioo (p-(e.1+1)) (p+(e.2+1))

def mixedTriple (p : ℕ) (t : Σ _ : ℕ × ℕ, ℕ) : Finset ℕ :=
  {p-(t.1.1+1),t.2,p+(t.1.2+1)}

variable {p a b : ℕ} {T : Finset (ℕ × ℕ)}
theorem mixed_payment (hp : a < p) (hT : T ⊆ range a ×ˢ range b) (u : ℕ) :
    u*T.card ≤ (T.sigma (middleSites p)).card + triLoss (u+1) a b := by
  let g (e : ℕ × ℕ) := u+1-(e.1+e.2+2)
  have he : triLoss (u+1) a b = ∑ e ∈ range a ×ˢ range b, g e := by
    rw [sum_product]
    rfl
  have hc : ∀ e ∈ T, u ≤ (middleSites p e).card + g e := by
    intro e he
    have h := mem_range.mp (mem_product.mp (hT he)).1
    unfold middleSites g
    rw [Nat.card_Ioo]
    omega
  rw [he,card_sigma]
  have h := sum_le_sum hc
  rw [sum_const,nsmul_eq_mul,mul_comm,sum_add_distrib] at h
  exact h.trans (Nat.add_le_add_left (sum_le_sum_of_subset hT) _)

private theorem mixed_inj (hp : a < p) (hT : T ⊆ range a ×ˢ range b) :
    Set.InjOn (mixedTriple p) (↑(T.sigma (middleSites p)) : Set (Σ _ : ℕ × ℕ, ℕ)) := by
  rintro ⟨⟨i,j⟩,x⟩ h ⟨⟨k,l⟩,y⟩ g eq
  obtain ⟨h₁,h₂⟩ := mem_sigma.mp h
  obtain ⟨g₁,g₂⟩ := mem_sigma.mp g
  have hi := mem_range.mp (mem_product.mp (hT h₁)).1
  have hk := mem_range.mp (mem_product.mp (hT g₁)).1
  change x ∈ Ioo (p-(i+1)) (p+(j+1)) at h₂
  change y ∈ Ioo (p-(k+1)) (p+(l+1)) at g₂
  rw [mem_Ioo] at h₂ g₂
  change ({p-(i+1),x,p+(j+1)} : Finset ℕ) = {p-(k+1),y,p+(l+1)} at eq
  have h₃ := Finset.ext_iff.mp eq
  have h₄ := (h₃ (p-(i+1))).mp (by simp)
  have h₅ := (h₃ (p-(k+1))).mpr (by simp)
  have h₆ := (h₃ (p+(j+1))).mp (by simp)
  have h₇ := (h₃ (p+(l+1))).mpr (by simp)
  have h₈ := (h₃ x).mp (by simp)
  simp only [mem_insert,mem_singleton] at h₄ h₅ h₆ h₇ h₈
  change i < a at hi
  change k < a at hk
  have e₁ : i=k := by omega
  have e₂ : j=l := by omega
  have e₃ : x=y := by omega
  subst k l y
  rfl

theorem triple_payment (hp : a < p) (hT : T ⊆ range a ×ˢ range b)
    (W : Finset (Finset ℕ))
    (hL : (Icc (p-a) p).powersetCard 3 ⊆ W)
    (hR : (Icc p (p+b)).powersetCard 3 ⊆ W)
    (hM : ∀ e ∈ T, (Icc (p-(e.1+1)) (p+(e.2+1))).powersetCard 3 ⊆ W)
    (u : ℕ) :
    12*u*T.card ≤ 12*W.card + (u+1)^3 + 2*(a+b) := by
  let L := (Icc (p-a) p).powersetCard 3
  let R := (Icc p (p+b)).powersetCard 3
  let S := T.sigma (middleSites p)
  let M := S.image (mixedTriple p)
  have hd : Disjoint L R := by
    apply disjoint_left.mpr
    intro t ht hu
    obtain ⟨hl,hc⟩ := mem_powersetCard.mp ht
    have hr := (mem_powersetCard.mp hu).1
    have hs : t ⊆ {p} := by
      intro x hx
      exact mem_singleton.mpr (le_antisymm (mem_Icc.mp (hl hx)).2 (mem_Icc.mp (hr hx)).1)
    have := card_le_card hs
    rw [card_singleton] at this
    omega
  have hD : Disjoint (L ∪ R) M := by
    apply disjoint_left.mpr
    intro t ht hu
    obtain ⟨⟨e,x⟩,he,rfl⟩ := mem_image.mp hu
    have hi := mem_range.mp (mem_product.mp (hT (mem_sigma.mp he).1)).1
    rcases mem_union.mp ht with h|h
    · have := (mem_Icc.mp ((mem_powersetCard.mp h).1
        (show p+(e.2+1) ∈ mixedTriple p ⟨e,x⟩ by simp [mixedTriple]))).2
      omega
    · have := (mem_Icc.mp ((mem_powersetCard.mp h).1
        (show p-(e.1+1) ∈ mixedTriple p ⟨e,x⟩ by simp [mixedTriple]))).1
      omega
  have hMW : M ⊆ W := by
    intro t ht
    obtain ⟨⟨e,x⟩,he,rfl⟩ := mem_image.mp ht
    obtain ⟨he,hx⟩ := mem_sigma.mp he
    change x ∈ Ioo (p-(e.1+1)) (p+(e.2+1)) at hx
    obtain ⟨hl,hr⟩ := mem_Ioo.mp hx
    apply hM e he
    apply mem_powersetCard.mpr
    change ({p-(e.1+1),x,p+(e.2+1)} : Finset ℕ) ⊆ _ ∧ _
    refine ⟨?_,?_⟩
    · intro z hz
      simp only [mem_insert,mem_singleton] at hz
      apply mem_Icc.mpr
      omega
    · change ({p-(e.1+1),x,p+(e.2+1)} : Finset ℕ).card = 3
      rw [card_insert_of_not_mem (by simp [hl.ne,(hl.trans hr).ne]),card_pair hr.ne]
  have h := card_le_card (union_subset (union_subset hL hR) hMW)
  rw [card_union_of_disjoint hD,card_union_of_disjoint hd] at h
  have h₁ : L.card = (a+1).choose 3 := by
    unfold L
    rw [card_powersetCard,Nat.card_Icc,show p+1-(p-a)=a+1 by omega]
  have h₂ : R.card = (b+1).choose 3 := by
    unfold R
    rw [card_powersetCard,Nat.card_Icc,show p+b+1-p=b+1 by omega]
  have h₃ : M.card = (T.sigma (middleSites p)).card := card_image_of_injOn (mixed_inj hp hT)
  rw [h₁,h₂,h₃] at h
  nlinarith only [h,mixed_payment hp hT u,tri_loss_bound (u+1) a b,
    choose3_eq (a+1),choose3_eq (b+1)]

#print axioms triple_payment
end Erdos272.Nonstarred.Cutoff820.AllOrders
