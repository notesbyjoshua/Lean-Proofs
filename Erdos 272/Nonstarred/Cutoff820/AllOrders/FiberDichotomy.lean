import Nonstarred.Cutoff820.AllOrders.FiberOwners

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber
open Finset
open scoped Classical

variable {n k d u y t ρ b w c : ℕ} {F S C : Finset (Finset ℕ)}
variable {P : Finset ℕ → Finset ℕ} {a f g l r : Finset ℕ → ℕ}

theorem grid_rectangle (hpos : ρ < b) (hs : S.Nonempty)
    (he : ∀ I ∈ S, b ≤ f I ∧ f I ≤ c ∧ c ≤ g I ∧ g I ≤ n)
    (hinj : ∀ I ∈ S, ∀ J ∈ S, f I = f J → g I = g J → I = J) :
    4*S.card ≤ (n+1-ρ)^2 := by
  have h : S.card ≤ (Icc b c ×ˢ Icc c n).card := by
    apply card_le_card_of_injOn (fun I => (f I,g I))
    · intro I hi
      obtain ⟨h₁,h₂,h₃⟩ := he I hi
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨h₁,h₂⟩,mem_Icc.mpr h₃⟩
    · intro I hi J hj e
      exact hinj I hi J hj (Prod.mk.inj e).1 (Prod.mk.inj e).2
  rw [card_product,Nat.card_Icc,Nat.card_Icc] at h
  obtain ⟨I,hi⟩ := hs
  have := he I hi
  have hb : c+1-b+(n+1-c) ≤ n+1-ρ := by omega
  apply le_trans _ (Nat.pow_le_pow_left hb 2)
  rcases le_total (c+1-b) (n+1-c) with hu|hu <;>
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hu <;>
    rw [hj] at h ⊢ <;> nlinarith only [h,Nat.zero_le (j*j)]

set_option maxHeartbeats 1800000 in
/-- The far alternative pays one early rectangle and one late triangle.
Without a far owner the unmodified cut bound applies to the entire clique. -/
theorem clique_alternatives (B : BlockClique n k d u y F C P a)
    (ht : t = cliqueWidth d u) (hw : w = (t-1)*d) (hrp : ρ = (k-t)*d+1)
    (hk : 2*t ≤ k+1) (hd : 0 < d) (hs : S ⊆ ordinaryRows F)
    (hlen : ∀ I ∈ S, t*d ≤ I.card) (hn : S.Nonempty) :
    C.card ≤ cutCap n S.card w ∨
    (4*S.card ≤ (n+1-ρ)^2 ∧ S.card ≤ w*(n-ρ-w)+tri (n+1-C.card-w)) := by
  obtain ⟨c,l,r,h⟩ := ordinary_frame B.admiss hs
  have ht' : 2 ≤ t := by rw [ht]; exact Nat.le_add_right _ _
  have hw' : 0 < w := by rw [hw]; exact Nat.mul_pos (by omega) hd
  have et : t*d = w+d := by
    rw [hw,← Nat.succ_mul,show (t-1).succ=t by omega]
  obtain ⟨L,hL,hmin⟩ := exists_min_image S l hn
  obtain ⟨R,hR,hmax⟩ := exists_max_image S r hn
  have ends (I) (hi : I ∈ S) :
      1 ≤ l I ∧ l I+w ≤ r I ∧ r I ≤ n ∧ I.card+l I = r I+1 := by
    have he : I.card = r I+1-l I := (congrArg Finset.card (h.rep I hi)).trans (Nat.card_Icc _ _)
    have := h.ends I hi
    have := hlen I hi
    omega
  have inj (I) (hi : I ∈ S) (J) (hj : J ∈ S) (e₁ : l I = l J) (e₂ : r I = r J) :
      I = J := by rw [h.rep I hi,h.rep J hj,e₁,e₂]
  let b := fun A => a A+((P A).card-1)*d
  have core (A) (ha : A ∈ C) :
      1 ≤ a A ∧ b A ≤ n ∧ a A+ρ+w ≤ b A+1 ∧ a A ≤ y ∧ y+w ≤ b A ∧
      ∀ x ∈ P A, a A ≤ x ∧ x ≤ b A := by
    have hj := B.large A ha
    have hb (x) (hx : x ∈ P A) : a A ≤ x ∧ x ≤ b A := by
      rw [B.rep A ha] at hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      have := Nat.mul_le_mul_right d (show i ≤ (P A).card-1 by have := mem_range.mp hi; omega)
      unfold b
      omega
    have mem (i) (hi : i < (P A).card) : a A+i*d ∈ P A := by
      rw [B.rep A ha]
      exact mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩
    have board (x) (hx : x ∈ P A) :=
      B.admiss.1.1.1 A (mem_filter.mp (B.sub ha)).1 x ((B.core A ha).sub hx)
    have h₁ := (board _ (mem 0 (by omega))).1
    have h₂ : b A ≤ n := (board _ (mem ((P A).card-1) (by omega))).2
    have hy := B.shared A ha
    rw [← ht] at hy
    have h₃ := (hb _ (hy (mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩))).1
    have h₄ := (hb _ (hy (mem_image.mpr ⟨t-1,mem_range.mpr (by omega),rfl⟩))).2
    simp only [zero_mul,add_zero] at h₁ h₃
    have gap : (k-t)*d+(t-1)*d ≤ ((P A).card-1)*d := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    refine ⟨h₁,h₂,?_,h₃,by omega,hb⟩
    unfold b
    omega
  have hit (A) (ha : A ∈ C) (I) (hi : I ∈ S)
      (hmiss : b A < l I ∨ r I < a A) :
      ∃ x ∈ A \ P A, l I ≤ x ∧ x ≤ r I := by
    obtain ⟨x,hx⟩ := admissible_members_meet B.admiss (mem_filter.mp (B.sub ha)).1
      (mem_filter.mp (hs hi)).1
    obtain ⟨hx,hi'⟩ := mem_inter.mp hx
    rw [h.rep I hi] at hi'
    have he := mem_Icc.mp hi'
    exact ⟨x,mem_sdiff.mpr ⟨hx,fun hp => by have := (core A ha).2.2.2.2.2 x hp; omega⟩,he⟩
  have exclude (A) (ha : A ∈ C) (I) (hi : I ∈ S) (hl : l I+w ≤ b A)
      (hr : a A+w ≤ r I) (x) (hx : x ∈ A \ P A) : ¬(l I ≤ x ∧ x ≤ r I) := by
    have hne : A ≠ I := fun e => (mem_filter.mp (B.sub ha)).2
      (e.symm ▸ interval_ap B.admiss (hs hi))
    have hj := B.large A ha
    have hsize := hlen I hi
    rw [h.rep I hi] at hsize
    unfold b at hl
    rw [hw] at hl hr
    obtain ⟨z,hz⟩ := wide_block hd ht' (by omega : t ≤ (P A).card) hl hr hsize
    have hz' : block z d t ⊆ P A := by rw [B.rep A ha]; exact hz.trans inter_subset_left
    have hz'' : block z d t ⊆ I := by rw [h.rep I hi]; exact hz.trans inter_subset_right
    rw [ht] at hz' hz''
    have hh := (B.core A ha).width_excludes (Subset.refl _)
      (B.admiss.1.1.2 A (mem_filter.mp (B.sub ha)).1 I (mem_filter.mp (hs hi)).1 hne) hz' hz''
    intro hm
    exact disjoint_left.mp hh hx (by rw [h.rep I hi]; exact mem_Icc.mpr hm)
  by_cases hleft : ∃ D ∈ C, b D < l L+w
  · obtain ⟨D,hD,hfar⟩ := hleft
    have hD' := core D hD
    have hp : ρ < l L := by omega
    have bounds (I) (hi : I ∈ S) :
        l L ≤ l I ∧ l I ≤ c ∧ c ≤ r I ∧ l I+w ≤ r I ∧ r I ≤ n := by
      have := hmin I hi
      have := h.ends I hi
      have := ends I hi
      omega
    refine Or.inr ⟨grid_rectangle (c := c) hp hn (fun I hi => by have := bounds I hi; omega) inj,
      charge_grid B hp ⟨L,hL,rfl⟩ bounds inj (z := id) (fun _ hx => hx)
        (fun _ _ _ _ e => e) ?_⟩
    intro A ha
    refine ⟨b A,fun I hi hh => hit A ha I hi (Or.inl hh),?_⟩
    intro I hi hl x hx hx'
    have := core A ha
    have := bounds I hi
    exact lt_of_not_ge fun he => exclude A ha I hi hl (by omega) x hx ⟨hx',he⟩
  push_neg at hleft
  by_cases hright : ∃ D ∈ C, r R < a D+w
  · obtain ⟨D,hD,hfar⟩ := hright
    have hD' := core D hD
    let z := fun x : ℕ => n+1-x
    let f := fun I => z (r I)
    let g := fun I => z (l I)
    have hp : ρ < f R := by unfold f z; omega
    have bounds (I) (hi : I ∈ S) :
        f R ≤ f I ∧ f I ≤ z c ∧ z c ≤ g I ∧ f I+w ≤ g I ∧ g I ≤ n := by
      have := hmax I hi
      have := h.ends I hi
      have := ends I hi
      unfold f g z
      omega
    have hinj (I) (hi : I ∈ S) (J) (hj : J ∈ S) (e₁ : f I = f J) (e₂ : g I = g J) :
        I = J := by
      have := ends I hi
      have := ends J hj
      unfold f z at e₁
      unfold g z at e₂
      exact inj I hi J hj (by omega) (by omega)
    refine Or.inr ⟨grid_rectangle (c := z c) hp hn
      (fun I hi => by have := bounds I hi; omega) hinj,
      charge_grid B hp ⟨R,hR,rfl⟩ bounds hinj (z := z) ?_ ?_ ?_⟩
    · intro x hx
      exact mem_Icc.mpr (by have := mem_Icc.mp hx; unfold z; omega)
    · intro x hx s hs' he
      have := mem_Icc.mp hx
      have := mem_Icc.mp hs'
      unfold z at he
      omega
    intro A ha
    refine ⟨z (a A),?_,?_⟩
    · intro I hi hh
      have := ends I hi
      unfold f z at hh
      obtain ⟨x,hx,he⟩ := hit A ha I hi (Or.inr (by omega))
      exact ⟨x,hx,by unfold f g z; omega⟩
    intro I hi hl x hx hx'
    have := ends I hi
    have := hmax I hi
    have := core A ha
    have := B.admiss.1.1.1 A (mem_filter.mp (B.sub ha)).1 x (mem_sdiff.mp hx).1
    unfold f z at hl hx'
    have := exclude A ha I hi (by omega) (by omega) x hx
    unfold g z
    omega
  push_neg at hright
  left
  obtain ⟨T,hT,hcard,hcut⟩ := B.select (R := CutLabel S l r c w) (by
    intro A ha
    have g := B.core A ha
    have hj := B.large A ha
    rw [B.rep A ha] at g ⊢
    exact g.nonfar_cut B.admiss (B.sub ha) h hs ht hw (by omega) hlen
      ⟨L,hL,hleft A ha⟩ ⟨R,hR,hright A ha⟩)
  rw [← hcard]
  exact h.cuts hw' le_rfl hT hcut

end Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber
