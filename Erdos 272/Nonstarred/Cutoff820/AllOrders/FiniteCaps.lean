import Nonstarred.Cutoff820.AllOrders.FiniteCuts
import Nonstarred.Cutoff820.AllOrders.FiniteFormula

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

variable {n m L c p k d u y t w : ℕ} {F S C : Finset (Finset ℕ)}
variable {P : Finset ℕ → Finset ℕ} {a : Finset ℕ → ℕ}

structure BlockClique (n k d u y : ℕ) (F C : Finset (Finset ℕ))
    (P : Finset ℕ → Finset ℕ) (a : Finset ℕ → ℕ) : Prop where
  admiss : Admissible n F
  sub : C ⊆ crookedMembers F
  core : ∀ A ∈ C, CoreAt A (P A) d u
  large : ∀ A ∈ C, k ≤ (P A).card
  rep : ∀ A ∈ C, P A = block (a A) d (P A).card
  shared : ∀ A ∈ C, block y d (cliqueWidth d u) ⊆ P A

namespace BlockClique

variable (B : BlockClique n k d u y F C P a)
include B

theorem select {R : ℕ → Prop} (h : ∀ A ∈ C, ∃ x ∈ A \ P A, R x) :
    ∃ D : Finset ℕ, D ⊆ Icc 1 n ∧ D.card = C.card ∧ ∀ x ∈ D, R x := by
  choose! z hz hr using h
  have hf : C ⊆ F := B.sub.trans (filter_subset _ _)
  refine ⟨C.image z,?_,card_image_of_injOn ?_,?_⟩
  · intro x hx
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
    exact mem_Icc.mpr (B.admiss.1.1.1 A (hf ha) _ (mem_sdiff.mp (hz A ha)).1)
  · intro A ha D hd he
    by_contra ne
    have hh := (B.core A ha).width_excludes (B.core D hd).sub
      (B.admiss.1.1.2 A (hf ha) D (hf hd) ne) (B.shared A ha) (B.shared D hd)
    apply disjoint_left.mp hh (hz A ha)
    rw [he]
    exact (mem_sdiff.mp (hz D hd)).1
  · intro x hx
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
    exact hr A ha

theorem exterior_cap (hk : cliqueWidth d u ≤ k) (ht : cliqueWidth d u*d ≤ L)
    (hn : n ≤ L+(k-cliqueWidth d u)*d) (hs : S ⊆ ordinaryRows F)
    (hl : ∀ I ∈ S, L ≤ I.card) : C.card + (S.biUnion id).card ≤ n := by
  have hF := B.admiss
  have board : S.biUnion id ⊆ Icc 1 n := by
    intro x hx
    obtain ⟨I,hi,hm⟩ := mem_biUnion.mp hx
    exact mem_Icc.mpr (hF.1.1.1 _ (mem_filter.mp (hs hi)).1 _ hm)
  have he (A) (ha : A ∈ C) : ∃ x ∈ A \ P A, x ∉ S.biUnion id := by
    have g := B.core A ha
    obtain ⟨x,hx⟩ := g.label hF (B.sub ha)
    refine ⟨x,hx,?_⟩
    intro hm
    obtain ⟨I,hi,hm⟩ := mem_biUnion.mp hm
    have hne : A ≠ I := fun e => (mem_filter.mp (B.sub ha)).2 (e.symm ▸ interval_ap hF (hs hi))
    have hs' := hl I hi
    obtain ⟨hf,l,r,rfl⟩ := mem_filter.mp (hs hi)
    change x ∈ Icc l r at hm
    have hl' := (hF.1.1.1 _ hf l (mem_Icc.mpr ⟨le_rfl,by have := mem_Icc.mp hm; omega⟩)).1
    have hr' := (hF.1.1.1 _ hf r (mem_Icc.mpr ⟨by have := mem_Icc.mp hm; omega,le_rfl⟩)).2
    have hblock : block (a A) d k ⊆ P A := by
      rw [B.rep A ha]
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨i,mem_range.mpr ((mem_range.mp hi).trans_le (B.large A ha)),rfl⟩
    exact disjoint_left.mp (g.exterior hF (mem_filter.mp (B.sub ha)).1 hf hk hblock
      hl' hr' (ht.trans hs') (by omega) hne) hx hm
  obtain ⟨D,hd,hdc,hout⟩ := B.select he
  have sub : D ⊆ Icc 1 n \ S.biUnion id := fun x hx => mem_sdiff.mpr ⟨hd hx,hout x hx⟩
  have h := Nat.add_le_add_right (card_le_card sub) (S.biUnion id).card
  rwa [hdc,card_sdiff_add_card_eq_card board,Nat.card_Icc,Nat.add_sub_cancel] at h

theorem exterior_price {N : ℕ} (hk : cliqueWidth d u ≤ k) (ht : cliqueWidth d u*d ≤ L)
    (hn : n ≤ L+(k-cliqueWidth d u)*d) (hm : 1 ≤ m) (hl : m ≤ L)
    (hs : ∀ A ∈ ordinaryRows F, m ≤ A.card) (hp : p ≤ (ordinaryRows F).card)
    (h : N = 0 ∨ stockValue n m + stockValue (N-1) L < p + stockValue n L) :
    C.card ≤ n-N := by
  have h₁ := long_union_lower B.admiss hm hl hs hp h
  have h₂ := B.exterior_cap hk ht hn (S := longOrdinary F L)
    (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
  omega

theorem cut_price (ht : t = cliqueWidth d u) (hw : w = (t-1)*d)
    (hk : 2*t ≤ k+1) (hd : 0 < d) (hs : S ⊆ ordinaryRows F)
    (hl : ∀ I ∈ S, L ≤ I.card) (hlen : t*d ≤ L)
    (hp : p ≤ S.card) (hlarge : lengthStock (n-((k-t)*d+1)) L < p) :
    C.card ≤ cutCap n p w := by
  obtain ⟨c,l,r,h⟩ := ordinary_frame B.admiss hs
  have h₂ : 2 ≤ t := by rw [ht]; exact Nat.le_add_right _ _
  have hw' : 0 < w := by rw [hw]; exact Nat.mul_pos (by omega) hd
  have hu : n-((k-t)*d+1) < (S.biUnion id).card := by
    apply lt_of_not_ge
    intro he
    exact not_le_of_gt hlarge ((hp.trans (ordinary_union_stock B.admiss hs hl)).trans (stock_mono L he))
  have he (A) (ha : A ∈ C) : ∃ x ∈ A \ P A, CutLabel S l r c w x := by
    let j := (P A).card
    have hj : k ≤ j := B.large A ha
    have g := B.core A ha
    have eq : P A = block (a A) d j := B.rep A ha
    rw [eq] at g ⊢
    have board : block (a A) d j ⊆ Icc 1 n := g.sub.trans
      (fun _ hx => mem_Icc.mpr (B.admiss.1.1.1 A (mem_filter.mp (B.sub ha)).1 _ hx))
    have hlo := (mem_Icc.mp (board (mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩))).1
    simp only [zero_mul,add_zero] at hlo
    have hhi := (mem_Icc.mp (board (mem_image.mpr ⟨j-1,mem_range.mpr (by omega),rfl⟩))).2
    have hwk : (k-t)*d+w ≤ (j-1)*d := by
      rw [hw,← Nat.add_mul]
      exact Nat.mul_le_mul_right d (by omega)
    refine g.nonfar_cut B.admiss (B.sub ha) h hs ht hw (by omega)
      (fun I hi => hlen.trans (hl I hi)) ?_ ?_
    · by_contra! hn
      have sub : S.biUnion id ⊆ Icc ((k-t)*d+2) n := by
        intro x hx
        obtain ⟨I,hi,hm⟩ := mem_biUnion.mp hx
        change x ∈ I at hm
        rw [h.rep I hi] at hm
        have := mem_Icc.mp hm
        have := hn I hi
        have := h.ends I hi
        exact mem_Icc.mpr (by omega)
      have := card_le_card sub
      rw [Nat.card_Icc] at this
      omega
    · by_contra! hn
      have sub : S.biUnion id ⊆ Icc 1 (n-((k-t)*d+1)) := by
        intro x hx
        obtain ⟨I,hi,hm⟩ := mem_biUnion.mp hx
        change x ∈ I at hm
        rw [h.rep I hi] at hm
        have := mem_Icc.mp hm
        have := hn I hi
        have := h.ends I hi
        exact mem_Icc.mpr (by omega)
      have := card_le_card sub
      rw [Nat.card_Icc] at this
      omega
  obtain ⟨D,hd',hcard,hc⟩ := B.select he
  rw [← hcard]
  exact h.cuts hw' hp hd' hc

#print axioms select
#print axioms exterior_cap
#print axioms exterior_price
#print axioms cut_price
end BlockClique
end Erdos272.Nonstarred.Cutoff820.AllOrders

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

private theorem stair_size (j : ℕ) :
    ((range j).sigma fun i => range (i+1)).card = triangleSum j := by
  simp only [card_sigma,card_range]
  induction j with
  | zero => rfl
  | succ j ih => rw [sum_range_succ,ih,triangle_step]

/-- In coordinates measured from the far end, discard the first w starts.
There are at most w*(n-rp) such intervals. Among the rest, at most
triangleSum j omit fewer than j sites of the remaining board. -/
theorem trim_short {n rp w j z : ℕ} {S : Finset (Finset ℕ)}
    (f g : Finset ℕ → ℕ) (hz : rp < z)
    (hends : ∀ I ∈ S, z ≤ f I ∧ f I ≤ g I ∧ g I ≤ n ∧ I.card+f I = g I+1)
    (hinj : ∀ I ∈ S, ∀ J ∈ S, f I = f J → g I = g J → I = J)
    (hq : w*(n-rp)+triangleSum j < S.card) :
    ∃ I ∈ S, z+w ≤ f I ∧ I.card ≤ n-rp-w-j := by
  let B := S.filter fun I => f I < z+w
  have hb : B.card ≤ w*(n-rp) := by
    have he : (range w ×ˢ range (n-rp)).card = w*(n-rp) := by simp
    rw [← he]
    apply card_le_card_of_injOn (fun I => (f I-z,n-g I))
    · intro I hi
      obtain ⟨hi,hl⟩ := mem_filter.mp hi
      have := hends I hi
      exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
    · intro I hi J hj e
      have hi' := (mem_filter.mp hi).1
      have hj' := (mem_filter.mp hj).1
      have := hends I hi'
      have := hends J hj'
      simp only [Prod.mk.injEq] at e
      exact hinj I hi' J hj' (by omega) (by omega)
  let T := S.filter fun I => ¬ f I < z+w
  by_contra! hh
  have hT : T.card ≤ triangleSum j := by
    rw [← stair_size]
    let x := fun I => f I-(z+w)
    let y := fun I => n-g I
    apply card_le_card_of_injOn (fun I => (⟨x I+y I,x I⟩ : Σ _ : ℕ, ℕ))
    · intro I hi
      obtain ⟨hi,hl⟩ := mem_filter.mp hi
      have := hends I hi
      have := hh I hi (by omega)
      exact mem_sigma.mpr ⟨mem_range.mpr (by dsimp [x,y]; omega),
        mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_right (x I) (y I)))⟩
    · intro I hi J hj e
      obtain ⟨hi,h₁⟩ := mem_filter.mp hi
      obtain ⟨hj,h₂⟩ := mem_filter.mp hj
      have := hends I hi
      have := hends J hj
      have e₁ : x I+y I = x J+y J := congrArg Sigma.fst e
      have e₂ : x I = x J := congrArg (fun p : Σ _ : ℕ, ℕ => p.2) e
      unfold x y at e₁
      unfold x at e₂
      exact hinj I hi J hj (by omega) (by omega)
  have he : B.card+T.card = S.card :=
    filter_card_add_filter_neg_card_eq_card (s := S) (fun I => f I < z+w)
  omega

variable {n L c p k d u y t w j rp : ℕ} {F S C : Finset (Finset ℕ)}
variable {P : Finset ℕ → Finset ℕ} {a l r : Finset ℕ → ℕ}
namespace BlockClique
variable (B : BlockClique n k d u y F C P a)
include B

theorem cut_or_interval (h : IntervalFrame n c S l r) (hw : 0 < w) (hp : p ≤ S.card)
    (J : Finset ℕ) (he : ∀ A ∈ C, ∃ x ∈ A \ P A, CutLabel S l r c w x ∨ x ∈ J) :
    C.card ≤ cutCap n p w + J.card := by
  obtain ⟨D,hd,heq,hc⟩ := B.select he
  have hh := h.cuts hw hp (D := D \ J) (sdiff_subset.trans hd)
    (fun x hx => (hc x (mem_sdiff.mp hx).1).resolve_right (mem_sdiff.mp hx).2)
  have hi := (card_le_card (show D ⊆ (D \ J) ∪ J from by
    intro x hx
    by_cases ht : x ∈ J
    · exact mem_union_right _ ht
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,ht⟩))).trans (card_union_le _ _)
  omega

set_option maxHeartbeats 1000000 in
/-- No deletion of cut labels is needed. When a far row exists, a
single surviving interval accounts for all rows without a cut label. -/
theorem far_price (ht : t = cliqueWidth d u) (hw : w = (t-1)*d)
    (hk : 2*t ≤ k+1) (hd : 0 < d) (hs : S ⊆ ordinaryRows F)
    (hlen : ∀ I ∈ S, t*d ≤ I.card) (hp : p ≤ S.card)
    (hrp : rp = (k-t)*d+1) (hq : w*(n-rp)+triangleSum j < p) :
    C.card ≤ cutCap n p w + (n-rp-w-j) := by
  obtain ⟨c,l,r,h⟩ := ordinary_frame B.admiss hs
  have ht' : 2 ≤ t := by rw [ht]; exact Nat.le_add_right _ _
  have hw' : 0 < w := by rw [hw]; exact Nat.mul_pos (by omega) hd
  have et : t*d = w+d := by
    rw [hw,← Nat.succ_mul,show (t-1).succ=t by omega]
  have hn : S.Nonempty := card_pos.mp (by omega)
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
      1 ≤ a A ∧ b A ≤ n ∧ a A+rp+w ≤ b A+1 ∧ a A ≤ y ∧ y+w ≤ b A ∧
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
  have chooseJ : ∃ J : Finset ℕ, J.card ≤ n-rp-w-j ∧
      ∀ A ∈ C, (l L+w ≤ b A ∧ a A+w ≤ r R) ∨ (J ∈ S ∧ Disjoint (P A) J) := by
    by_cases hleft : ∃ A ∈ C, b A < l L+w
    · obtain ⟨A,ha,he⟩ := hleft
      have ca := core A ha
      have er := ends R hR
      have := hmin R hR
      obtain ⟨J,hJ,hlo,hsize⟩ := trim_short l r (by omega : rp < l L)
        (fun I hi => by have := ends I hi; have := hmin I hi; omega)
        inj (hq.trans_le hp)
      refine ⟨J,hsize,?_⟩
      intro D hD
      have cd := core D hD
      by_cases hh : l L+w ≤ b D
      · exact Or.inl ⟨hh,by omega⟩
      refine Or.inr ⟨hJ,disjoint_left.mpr ?_⟩
      intro x hx hm
      have := cd.2.2.2.2.2 x hx
      rw [h.rep J hJ] at hm
      have := mem_Icc.mp hm
      omega
    push_neg at hleft
    by_cases hright : ∃ A ∈ C, r R < a A+w
    · obtain ⟨A,ha,he⟩ := hright
      have ca := core A ha
      obtain ⟨J,hJ,hlo,hsize⟩ := trim_short (fun I => n+1-r I) (fun I => n+1-l I)
        (by omega : rp < n+1-r R)
        (fun I hi => by
          change n+1-r R ≤ n+1-r I ∧ n+1-r I ≤ n+1-l I ∧ n+1-l I ≤ n ∧
            I.card+(n+1-r I) = n+1-l I+1
          have := ends I hi
          have := hmax I hi
          omega)
        (fun I hi K hk e₁ e₂ => by
          have := ends I hi
          change n+1-r I = n+1-r K at e₁
          change n+1-l I = n+1-l K at e₂
          have := ends K hk
          exact inj I hi K hk (by omega) (by omega)) (hq.trans_le hp)
      refine ⟨J,hsize,?_⟩
      intro D hD
      by_cases hh : a D+w ≤ r R
      · exact Or.inl ⟨hleft D hD,hh⟩
      refine Or.inr ⟨hJ,disjoint_left.mpr ?_⟩
      intro x hx hm
      have := (core D hD).2.2.2.2.2 x hx
      rw [h.rep J hJ] at hm
      have := mem_Icc.mp hm
      have := ends J hJ
      have := ends R hR
      omega
    push_neg at hright
    exact ⟨∅,by simp,fun A ha => Or.inl ⟨hleft A ha,hright A ha⟩⟩
  obtain ⟨J,hsize,hJ⟩ := chooseJ
  refine le_trans (B.cut_or_interval h hw' hp J ?_) (Nat.add_le_add_left hsize _)
  intro A ha
  rcases hJ A ha with ⟨hl,hr⟩|⟨hi,hdis⟩
  · have g := B.core A ha
    have hj := B.large A ha
    rw [B.rep A ha] at g ⊢
    obtain ⟨x,hx,hcut⟩ := g.nonfar_cut B.admiss (B.sub ha) h hs ht hw (by omega) hlen
      ⟨L,hL,hl⟩ ⟨R,hR,hr⟩
    exact ⟨x,hx,Or.inl hcut⟩
  · obtain ⟨x,hx⟩ := admissible_members_meet B.admiss (mem_filter.mp (B.sub ha)).1
      (mem_filter.mp (hs hi)).1
    obtain ⟨ha,hx⟩ := mem_inter.mp hx
    exact ⟨x,mem_sdiff.mpr ⟨ha,fun h => disjoint_left.mp hdis h hx⟩,Or.inr hx⟩

#print axioms cut_or_interval
#print axioms far_price
end BlockClique
#print axioms trim_short
end Erdos272.Nonstarred.Cutoff820.AllOrders
