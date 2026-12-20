import Nonstarred.Cutoff820.AllOrders.FiberGrid
import Nonstarred.Cutoff820.AllOrders.FiniteCaps

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber
open Finset
open scoped Classical

variable {n k d u y t ρ b w c : ℕ} {F S C : Finset (Finset ℕ)}
variable {P : Finset ℕ → Finset ℕ} {a f g l r : Finset ℕ → ℕ} {z : ℕ → ℕ}

set_option maxHeartbeats 800000 in
/-- Orient coordinates toward the far end. For a fixed late interval J,
a core ending before J has a label in J. Otherwise its least label is
either before the grid or a right cut. The injection may depend on J. -/
theorem charge_grid (B : BlockClique n k d u y F C P a)
    (hpos : ρ < b) (hstart : ∃ I ∈ S, f I = b)
    (he : ∀ I ∈ S, b ≤ f I ∧ f I ≤ c ∧ c ≤ g I ∧ f I+w ≤ g I ∧ g I ≤ n)
    (hinj : ∀ I ∈ S, ∀ J ∈ S, f I = f J → g I = g J → I = J)
    (hz : ∀ x ∈ Icc 1 n, z x ∈ Icc 1 n) (hzi : Set.InjOn z ↑(Icc 1 n))
    (howner : ∀ A ∈ C, ∃ q,
      (∀ I ∈ S, q < f I → ∃ x ∈ A \ P A, f I ≤ z x ∧ z x ≤ g I) ∧
      (∀ I ∈ S, f I+w ≤ q → ∀ x ∈ A \ P A, f I ≤ z x → g I < z x)) :
    S.card ≤ w*(n-ρ-w)+tri (n+1-C.card-w) := by
  obtain ⟨L,hL,hb⟩ := hstart
  apply grid_bound hpos ⟨L,hL⟩ (fun I hi =>
    ⟨(he I hi).1,(he I hi).2.2.2⟩) hinj
  intro J hJ hj
  let T := rights S f g n b w
  let U := Ico (f J-b) (g J-b+1) \ T
  let W := Icc 1 (b-1) ∪ T.image (b+·) ∪ U.image (b+·)
  have hT (x : ℕ) (hx : x ∈ T) : b+x ∈ W :=
    mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨x,hx,rfl⟩))
  have chooseLabel (A) (ha : A ∈ C) : ∃ x ∈ A \ P A, z x ∈ W := by
    obtain ⟨q,meet,wide⟩ := howner A ha
    by_cases hq : q < b+w
    · obtain ⟨x,hx,hl,hr⟩ := meet J hJ (by omega)
      refine ⟨x,hx,?_⟩
      have ex : b+(z x-b) = z x := by omega
      by_cases hx' : z x-b ∈ T
      · exact ex ▸ hT _ hx'
      exact mem_union_right _ (mem_image.mpr ⟨z x-b,
        mem_sdiff.mpr ⟨mem_Ico.mpr (by omega),hx'⟩,ex⟩)
    obtain ⟨x,hx,hmin⟩ := exists_min_image _ z ((B.core A ha).label B.admiss (B.sub ha))
    have hz' := mem_Icc.mp (hz x (mem_Icc.mpr (B.admiss.1.1.1 A
      (mem_filter.mp (B.sub ha)).1 _ (mem_sdiff.mp hx).1)))
    refine ⟨x,hx,?_⟩
    by_cases hlt : z x < b
    · exact mem_union_left _ (mem_union_left _ (mem_Icc.mpr ⟨hz'.1,by omega⟩))
    have hh := wide L hL (by omega) x hx (by omega)
    have hL' := he L hL
    have cut : RightCut S f g b w (z x) := by
      refine ⟨by omega,fun I hi => by have := he I hi; omega,q,by omega,?_,?_⟩
      · intro I hi hl
        by_contra! hn
        obtain ⟨s,hs,_,hg⟩ := meet I hi hn
        have := hmin s hs
        omega
      intro I hi hr
      by_contra! hn
      exact not_lt_of_ge hr (wide I hi hn x hx (by have := he I hi; omega))
    have ex : b+(z x-b) = z x := by omega
    have hm : z x-b ∈ T := mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [ex]⟩
    exact ex ▸ hT _ hm
  obtain ⟨D,hd,heq,hW⟩ := B.select chooseLabel
  have hc := card_le_card_of_injOn z (s := D) (t := W) (fun x hx => hW x hx)
    (fun _ hx _ hy => hzi (hd hx) (hd hy))
  rw [heq] at hc
  have bound := hc.trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
      card_image_le))
  simpa only [Nat.card_Icc,Nat.add_sub_cancel] using bound

end Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber
