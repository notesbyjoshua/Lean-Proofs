import Nonstarred.Cutoff820.AllOrders.Cuts
namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset

abbrev Grid := Finset (ℕ × ℕ)
def SplitAt (I : Grid) (x w : ℕ) := ∃ R,
  (∀ p ∈ I, p.2 ≤ x → p.1 ≤ R) ∧ (∀ p ∈ I, x < p.2 → R < p.1+w)

def flipGrid (I : Grid) := I.image Prod.swap
def squeeze (I : Grid) (x : ℕ) := I.image (fun p => (p.1, merge x p.2))

variable {I : Grid} {x w a b : ℕ}

theorem flip_twice (I : Grid) : flipGrid (flipGrid I) = I := by
  simp [flipGrid,image_image,Function.comp_def]

theorem flip_size (I : Grid) : (flipGrid I).card = I.card :=
  card_image_of_injective _ (fun _ _ he => by simpa using congrArg Prod.swap he)

theorem earlier_split {y : ℕ} (hy : y < x) (h : SplitAt I y w) :
    SplitAt (squeeze I x) y w := by
  obtain ⟨R,h₁,h₂⟩ := h
  refine ⟨R,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    simp only [merge]
    intro he
    apply h₁ q hq
    split at he <;> omega
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    simp only [merge]
    intro he
    apply h₂ q hq
    split at he <;> omega

theorem across_split {y : ℕ} (hw : 0 < w) (h : SplitAt (flipGrid I) y w) :
    SplitAt (flipGrid (squeeze I x)) y w := by
  obtain ⟨R,h₁,h₂⟩ := h
  refine ⟨merge x R,?_,?_⟩
  · intro p hp
    obtain ⟨_,hq0,rfl⟩ := mem_image.mp hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hq0
    intro he
    have le : q.2 ≤ R := h₁ _ (mem_image_of_mem Prod.swap hq) he
    change merge x q.2 ≤ _
    unfold merge
    split_ifs <;> omega
  · intro p hp
    obtain ⟨_,hq0,rfl⟩ := mem_image.mp hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hq0
    intro he
    exact (preserve_cut x R w R q.2 hw le_rfl (h₂ _ (mem_image_of_mem Prod.swap hq) he)).2

theorem squeeze_many (hw : 0 < w) (X Y : Finset ℕ)
    (hi : I ⊆ Icc 1 a ×ˢ Icc 1 b) (hx : X ⊆ Ico 1 b)
    (hs : ∀ i ∈ X, SplitAt I i w) (ht : ∀ j ∈ Y, SplitAt (flipGrid I) j w) :
    ∃ J : Grid, J ⊆ Icc 1 a ×ˢ Icc 1 (b-X.card) ∧
      I.card ≤ J.card + w*X.card ∧ ∀ j ∈ Y, SplitAt (flipGrid J) j w := by
  induction X using Finset.strongInductionOn generalizing I b with
  | _ X ih =>
    rcases X.eq_empty_or_nonempty with h|hn
    · subst X
      exact ⟨I,by simpa using hi,by simp,ht⟩
    let t := X.max' hn
    have htx : t ∈ X := max'_mem _ _
    obtain ⟨hl,hr⟩ := mem_Ico.mp (hx htx)
    have hsub : squeeze I t ⊆ Icc 1 a ×ˢ Icc 1 (b-1) := by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      obtain ⟨ha,hb⟩ := mem_product.mp (hi hq)
      obtain ⟨hlo,hhi⟩ := mem_Icc.mp hb
      refine mem_product.mpr ⟨ha,mem_Icc.mpr ?_⟩
      simp only [merge]
      split <;> omega
    have less (i) (hi : i ∈ X.erase t) : i < t :=
      (le_max' X i (mem_erase.mp hi).2).lt_of_ne (mem_erase.mp hi).1
    have hx' : X.erase t ⊆ Ico 1 (b-1) := by
      intro i hi
      have := less i hi
      exact mem_Ico.mpr ⟨(mem_Ico.mp (hx (mem_erase.mp hi).2)).1,by omega⟩
    obtain ⟨J,hJ,he,hf⟩ := ih _ (erase_ssubset htx) hsub hx'
      (fun i hi => earlier_split (less i hi) (hs i (mem_erase.mp hi).2))
      (fun j hj => across_split hw (ht j hj))
    obtain ⟨R,h₁,h₂⟩ := hs t htx
    have loss : I.card ≤ (squeeze I t).card + w := cut_loss I t R w h₁ h₂
    have eq := card_erase_add_one htx
    refine ⟨J,?_,?_,hf⟩
    · rwa [show b-X.card = b-1-(X.erase t).card by omega]
    · rw [← eq,Nat.mul_add,mul_one]
      omega

theorem grid_bound (hw : 0 < w) {X Y : Finset ℕ}
    (hi : I ⊆ Icc 1 a ×ˢ Icc 1 b) (hx : X ⊆ Ico 1 b) (hy : Y ⊆ Ico 1 a)
    (hs : ∀ i ∈ X, SplitAt I i w) (ht : ∀ j ∈ Y, SplitAt (flipGrid I) j w) :
    I.card ≤ (a-Y.card)*(b-X.card) + w*(X.card+Y.card) := by
  obtain ⟨J,hJ,he,hf⟩ := squeeze_many hw X Y hi hx hs ht
  have sub : flipGrid J ⊆ Icc 1 (b-X.card) ×ˢ Icc 1 a := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr (mem_product.mp (hJ hq)).symm
  obtain ⟨K,hK,hg,_⟩ := squeeze_many hw Y ∅ sub hy hf (by simp)
  have h := card_le_card hK
  rw [card_product,Nat.card_Icc,Nat.card_Icc,Nat.add_sub_cancel,Nat.add_sub_cancel,mul_comm] at h
  rw [flip_size] at hg
  rw [Nat.mul_add]
  omega

#print axioms grid_bound

theorem repeated_cut {X Y : Finset ℕ} {n : ℕ}
    (hw : 0 < w) (hn : a+b = n+1) (hi : I ⊆ Icc 1 a ×ˢ Icc 1 b)
    (hx : X ⊆ Ico 1 b) (hy : Y ⊆ Ico 1 a)
    (hs : ∀ i ∈ X, SplitAt I i w) (ht : ∀ j ∈ Y, SplitAt (flipGrid I) j w)
    (hsmall : 2*w < n+1) (hp : w*(n+1-w) < I.card) :
    X.card+Y.card ≤ n-2*w-Nat.sqrt (4*(I.card-w*(n+1-w))-1) := by
  apply cut_inverse hsmall hp
  intro i hle
  obtain ⟨S,hS,hs'⟩ := exists_subset_card_eq (s := X) (min_le_right i X.card)
  obtain ⟨T,hT,ht'⟩ := exists_subset_card_eq (s := Y) (show i-S.card ≤ Y.card by omega)
  have h := grid_bound hw hi (hS.trans hx) (hT.trans hy)
    (fun _ h => hs _ (hS h)) (fun _ h => ht _ (hT h))
  have ha := card_le_card (hT.trans hy)
  have hb := card_le_card (hS.trans hx)
  rw [Nat.card_Ico] at ha hb
  rw [show S.card+T.card = i by omega] at h
  rw [show n+1-i = (a-T.card)+(b-S.card) by omega]
  have hh : ∀ p q : ℕ, 4*(p*q) ≤ (p+q)^2 := by
    intro p q
    rcases le_total p q with l|l
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l; nlinarith
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l; nlinarith
  nlinarith only [h,hh (a-T.card) (b-S.card)]
#print axioms repeated_cut
end Erdos272.Nonstarred.Cutoff820.AllOrders
