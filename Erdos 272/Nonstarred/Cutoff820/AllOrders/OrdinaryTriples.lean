import Nonstarred.Cutoff820.AllOrders.TriplePayment
import Nonstarred.Basic
import Mathlib.Data.Finset.Lattice.Fold

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

noncomputable def ordinaryRows (F : Finset (Finset ℕ)) :=
  F.filter (fun A => ∃ x y, A = Icc x y)

noncomputable def intervalTriples (F : Finset (Finset ℕ)) :=
  (ordinaryRows F).biUnion (fun A => A.powersetCard 3)

variable {n p : ℕ} {F : Finset (Finset ℕ)}

theorem interval_coverage (hp : p ∈ Icc 1 n) (hF : Admissible n F)
    (hpiv : ∀ A ∈ ordinaryRows F, p ∈ A) (u : ℕ) :
    12*u*(ordinaryRows F).card ≤
      12*(intervalTriples F).card + (u+1)^3 + 12*u*n + 2*n := by
  obtain ⟨hp₁,hp₂⟩ := mem_Icc.mp hp
  let row (e : ℕ × ℕ) := Icc (p-(e.1+1)) (p+(e.2+1))
  let T := (range (p-1) ×ˢ range (n-p)).filter (fun e => row e ∈ F)
  let L := (Icc 1 p).image (fun x => Icc x p)
  let R := (Ioc p n).image (fun y => Icc p y)
  have hsub : ordinaryRows F ⊆ L ∪ R ∪ T.image row := by
    intro A ha
    have hpa := hpiv A ha
    obtain ⟨ha,x,y,rfl⟩ := mem_filter.mp ha
    obtain ⟨hx,hy⟩ := mem_Icc.mp hpa
    have h₁ := (hF.1.1.1 _ ha x (mem_Icc.mpr ⟨le_rfl,hx.trans hy⟩)).1
    have h₂ := (hF.1.1.1 _ ha y (mem_Icc.mpr ⟨hx.trans hy,le_rfl⟩)).2
    by_cases he : y=p
    · subst y
      exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨x,mem_Icc.mpr ⟨h₁,hx⟩,rfl⟩))
    by_cases hf : x=p
    · subst x
      exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨y,mem_Ioc.mpr ⟨by omega,h₂⟩,rfl⟩))
    let e := (p-x-1,y-p-1)
    have eq : row e = Icc x y := by
      change Icc (p-(p-x-1+1)) (p+(y-p-1+1)) = _
      rw [show p-(p-x-1+1)=x by omega,show p+(y-p-1+1)=y by omega]
    refine mem_union_right _ (mem_image.mpr ⟨e,mem_filter.mpr ⟨?_,eq.symm ▸ ha⟩,eq⟩)
    exact mem_product.mpr ⟨mem_range.mpr (by unfold e; dsimp; omega),
      mem_range.mpr (by unfold e; dsimp; omega)⟩
  have hc : (ordinaryRows F).card ≤ n + T.card := by
    have hl : L.card ≤ p := card_image_le.trans (by rw [Nat.card_Icc]; omega)
    have hr : R.card ≤ n-p := card_image_le.trans_eq (Nat.card_Ioc _ _)
    have h₀ := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le L R) card_image_le))
    omega
  have hmul := Nat.mul_le_mul_left (12*u) hc
  rw [Nat.mul_add] at hmul
  rcases T.eq_empty_or_nonempty with he|hne
  · rw [he,card_empty,mul_zero] at hmul
    omega
  obtain ⟨e,he,he'⟩ := exists_mem_eq_sup _ hne Prod.fst
  obtain ⟨f,hf,hf'⟩ := exists_mem_eq_sup _ hne Prod.snd
  have ha := mem_range.mp (mem_product.mp (mem_filter.mp he).1).1
  have hb := mem_range.mp (mem_product.mp (mem_filter.mp hf).1).2
  have hu : T ⊆ range (e.1+1) ×ˢ range (f.2+1) := by
    intro z hz
    rw [← he',← hf']
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := Prod.fst) hz)),
      mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := Prod.snd) hz))⟩
  have hall (z) (hz : z ∈ T) : (row z).powersetCard 3 ⊆ intervalTriples F := by
    intro t ht
    exact mem_biUnion.mpr ⟨row z,mem_filter.mpr ⟨(mem_filter.mp hz).2,_,_,rfl⟩,ht⟩
  have hL : (Icc (p-(e.1+1)) p).powersetCard 3 ⊆ intervalTriples F := by
    apply Subset.trans _ (hall e he)
    apply powersetCard_mono
    intro x hx
    have := mem_Icc.mp hx
    exact mem_Icc.mpr ⟨this.1,by omega⟩
  have hR : (Icc p (p+(f.2+1))).powersetCard 3 ⊆ intervalTriples F := by
    apply Subset.trans _ (hall f hf)
    apply powersetCard_mono
    intro x hx
    have := mem_Icc.mp hx
    exact mem_Icc.mpr ⟨by omega,this.2⟩
  have h := triple_payment (by omega : e.1+1 < p) hu _ hL hR hall u
  omega

#print axioms interval_coverage
end Erdos272.Nonstarred.Cutoff820.AllOrders
