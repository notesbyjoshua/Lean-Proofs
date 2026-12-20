import Nonstarred.Cutoff820.AllOrders.FiniteExterior
import Nonstarred.Cutoff820.AllOrders.FiniteStock
import Nonstarred.Cutoff820.AllOrders.CutFamily

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

variable {n w c p : ℕ} {F S : Finset (Finset ℕ)}
variable {l r : Finset ℕ → ℕ}

structure IntervalFrame (n c : ℕ) (S : Finset (Finset ℕ)) (l r : Finset ℕ → ℕ) : Prop where
  pivot : c ∈ Icc 1 n
  ends : ∀ I ∈ S, 1 ≤ l I ∧ l I ≤ c ∧ c ≤ r I ∧ r I ≤ n
  rep : ∀ I ∈ S, I = Icc (l I) (r I)

theorem ordinary_frame (hF : Admissible n F) (hs : S ⊆ ordinaryRows F) :
    ∃ c l r, IntervalFrame n c S l r := by
  obtain ⟨c,hc,hp⟩ := span_pivot hF
  have h (I) (hi : I ∈ S) : ∃ a b, I = Icc a b := (mem_filter.mp (hs hi)).2
  choose! l r hr using h
  refine ⟨c,l,r,hc,?_,hr⟩
  intro I hi
  have ha := (mem_filter.mp (hs hi)).1
  obtain ⟨x,hx,y,hy,h₁,h₂⟩ := hp I ha
  have e := hr I hi
  rw [e] at hx hy ha
  have hh := (mem_Icc.mp hx).1.trans h₁
  have ht := h₂.trans (mem_Icc.mp hy).2
  exact ⟨(hF.1.1.1 _ ha _ (mem_Icc.mpr ⟨le_rfl,hh.trans ht⟩)).1,hh,ht,
    (hF.1.1.1 _ ha _ (mem_Icc.mpr ⟨hh.trans ht,le_rfl⟩)).2⟩

def CutLabel (S : Finset (Finset ℕ)) (l r : Finset ℕ → ℕ) (c w x : ℕ) : Prop :=
  (c < x ∧ ∃ R, (∀ I ∈ S, r I < x → l I ≤ R) ∧ (∀ I ∈ S, x ≤ r I → R < l I+w)) ∨
  (x < c ∧ ∃ R, (∀ I ∈ S, l I ≤ x → r I ≤ R) ∧ (∀ I ∈ S, x < l I → R < r I+w))

def cutCap (n p w : ℕ) :=
  if 2*w < n+1 ∧ w*(n+1-w) < p then n-2*w-Nat.sqrt (4*(p-w*(n+1-w))-1) else n

theorem IntervalFrame.cuts (h : IntervalFrame n c S l r) (hw : 0 < w)
    (hp : p ≤ S.card) {D : Finset ℕ} (hd : D ⊆ Icc 1 n)
    (hc : ∀ x ∈ D, CutLabel S l r c w x) : D.card ≤ cutCap n p w := by
  unfold cutCap
  split
  case isFalse =>
    simpa [Nat.card_Icc] using card_le_card hd
  next hg =>
    obtain ⟨hsmall,hbig⟩ := hg
    let code := fun I => (l I,r I+1-c)
    let G := S.image code
    have size : G.card = S.card := by
      apply card_image_of_injOn
      intro I hi J hj e
      have hi' := h.ends I hi
      have hj' := h.ends J hj
      simp only [code,Prod.mk.injEq] at e
      rw [h.rep I hi,h.rep J hj,e.1,show r I = r J by omega]
    have grid : G ⊆ Icc 1 c ×ˢ Icc 1 (n+1-c) := by
      intro v hv
      obtain ⟨I,hi,rfl⟩ := mem_image.mp hv
      have := h.ends I hi
      simp only [code,mem_product,mem_Icc]
      omega
    let X := (D.filter fun x => c < x).image fun x => x-c
    let Y := D.filter fun x => ¬ c < x
    have hx : X ⊆ Ico 1 (n+1-c) := by
      intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      obtain ⟨hx,hcx⟩ := mem_filter.mp hx
      have := mem_Icc.mp (hd hx)
      exact mem_Ico.mpr (by omega)
    have hy : Y ⊆ Ico 1 c := by
      intro x hx
      obtain ⟨hx,hcx⟩ := mem_filter.mp hx
      have := mem_Icc.mp (hd hx)
      rcases hc x hx with h|h <;> exact mem_Ico.mpr (by omega)
    have hs (i) (hi : i ∈ X) : SplitAt G i w := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      obtain ⟨hx,hcx⟩ := mem_filter.mp hx
      obtain ⟨_,R,h₁,h₂⟩ := (hc x hx).resolve_right (fun he => by omega)
      refine ⟨R,?_,?_⟩
      · intro v hv
        obtain ⟨I,hi,rfl⟩ := mem_image.mp hv
        simp only [code]
        exact fun he => h₁ I hi (by omega)
      · intro v hv
        obtain ⟨I,hi,rfl⟩ := mem_image.mp hv
        simp only [code]
        exact fun he => h₂ I hi (by omega)
    have ht (x) (hx : x ∈ Y) : SplitAt (flipGrid G) x w := by
      obtain ⟨hx,hcx⟩ := mem_filter.mp hx
      obtain ⟨_,R,h₁,h₂⟩ := (hc x hx).resolve_left (fun he => hcx he.1)
      refine ⟨R+1-c,?_,?_⟩
      · intro v hv
        obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
        obtain ⟨I,hi,rfl⟩ := mem_image.mp hq
        exact fun he => Nat.sub_le_sub_right (Nat.succ_le_succ (h₁ I hi he)) c
      · intro v hv
        obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
        obtain ⟨I,hi,rfl⟩ := mem_image.mp hq
        intro he
        have := h₂ I hi he
        change _ < r I+1-c+w
        omega
    have card : X.card + Y.card = D.card := by
      unfold X Y
      rw [card_image_of_injOn,filter_card_add_filter_neg_card_eq_card]
      intro i hi j hj e
      have := (mem_filter.mp hi).2
      have := (mem_filter.mp hj).2
      change i-c = j-c at e
      omega
    have := mem_Icc.mp h.pivot
    have he := repeated_cut hw (n := n) (by omega : c+(n+1-c) = n+1)
      grid hx hy hs ht hsmall (by omega)
    rw [card,size] at he
    exact he.trans (Nat.sub_le_sub_left (Nat.sqrt_le_sqrt (by omega)) _)

#print axioms ordinary_frame
#print axioms IntervalFrame.cuts
end Erdos272.Nonstarred.Cutoff820.AllOrders


namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

variable {n c w a b d t k u : ℕ} {F S C : Finset (Finset ℕ)}
variable {l r : Finset ℕ → ℕ} {A P : Finset ℕ}

/-- A nonfar core is close enough to both extremes of the interval family.
The other two hypotheses express contact with the core or with a label,
and exclusion of labels from intervals that see a full block. -/
theorem IntervalFrame.witness (h : IntervalFrame n c S l r)
    {D : Finset ℕ} (hd : D.Nonempty) (hspan : a+w+w ≤ b)
    (hl : ∃ I ∈ S, l I+w ≤ b) (hr : ∃ I ∈ S, a+w ≤ r I)
    (meet : ∀ I ∈ S, Disjoint D I → l I ≤ b ∧ a ≤ r I)
    (wide : ∀ I ∈ S, l I+w ≤ b → a+w ≤ r I → Disjoint D I) :
    ∃ x ∈ D, CutLabel S l r c w x := by
  have mem (I) (hi : I ∈ S) (x) : x ∈ I ↔ l I ≤ x ∧ x ≤ r I := by
    exact (congrArg (fun J => x ∈ J) (h.rep I hi)).to_iff.trans mem_Icc
  obtain ⟨L,hL,hlo⟩ := hl
  obtain ⟨R,hR,hhi⟩ := hr
  by_cases hi : ∀ x ∈ D, ∃ I ∈ S, x ∈ I
  case neg =>
    push_neg at hi
    obtain ⟨x,hx,he⟩ := hi
    refine ⟨x,hx,?_⟩
    rcases lt_or_ge c x with hc|hc
    · exact Or.inl ⟨hc,n,fun I hI _ => by have := h.ends I hI; omega,
        fun I hI hy => (he I hI ((mem I hI x).mpr ⟨(h.ends I hI).2.1.trans hc.le,hy⟩)).elim⟩
    have hlt (I) (hI : I ∈ S) : x < l I := by
      have hh := mt (mem I hI x).mpr (he I hI)
      have := h.ends I hI
      omega
    exact Or.inr ⟨(hlt L hL).trans_le (h.ends L hL).2.1,0,
      fun I hI hy => (not_le_of_gt (hlt I hI) hy).elim,fun I hI _ => by
        have := h.ends I hI
        omega⟩
  by_cases he : a+w ≤ c
  · let x := D.min' hd
    have hx : x ∈ D := min'_mem _ _
    have hcx : c < x := by
      apply lt_of_not_ge
      intro hh
      obtain ⟨I,hI,hm⟩ := hi x hx
      have hI' := h.ends I hI
      have hL' := h.ends L hL
      by_cases hs : l I+w ≤ b
      · exact disjoint_left.mp (wide I hI hs (by omega)) hx hm
      have := (mem I hI x).mp hm
      exact disjoint_left.mp (wide L hL hlo (by omega)) hx ((mem L hL x).mpr (by omega))
    refine ⟨x,hx,Or.inl ⟨hcx,b,?_,?_⟩⟩
    · intro I hI hr
      refine (meet I hI ?_).1
      exact disjoint_left.mpr fun y hy hm =>
        (not_lt_of_ge (show x ≤ y from min'_le _ _ hy)) (((mem I hI y).mp hm).2.trans_lt hr)
    · intro I hI hr
      have := h.ends I hI
      apply lt_of_not_ge
      intro hh
      exact disjoint_left.mp (wide I hI hh (by omega)) hx ((mem I hI x).mpr (by omega))
  let x := D.max' hd
  have hx : x ∈ D := max'_mem _ _
  have hxc : x < c := by
    apply lt_of_not_ge
    intro hh
    obtain ⟨I,hI,hm⟩ := hi x hx
    have hI' := h.ends I hI
    have hR' := h.ends R hR
    by_cases hs : a+w ≤ r I
    · exact disjoint_left.mp (wide I hI (by omega) hs) hx hm
    have := (mem I hI x).mp hm
    exact disjoint_left.mp (wide R hR (by omega) hhi) hx ((mem R hR x).mpr (by omega))
  refine ⟨x,hx,Or.inr ⟨hxc,a+w-1,?_,?_⟩⟩
  · intro I hI hl
    have := h.ends I hI
    apply le_of_not_gt
    intro hh
    exact disjoint_left.mp (wide I hI (by omega) (by omega)) hx ((mem I hI x).mpr (by omega))
  · intro I hI hl
    have hd' : Disjoint D I := disjoint_left.mpr fun y hy hm =>
      (not_lt_of_ge (show y ≤ x from le_max' _ _ hy)) (hl.trans_le ((mem I hI y).mp hm).1)
    have := (meet I hI hd').2
    omega

theorem wide_block {l r : ℕ} (hd : 0 < d) (ht : 2 ≤ t) (hk : t ≤ k)
    (hl : l+(t-1)*d ≤ a+(k-1)*d) (hr : a+(t-1)*d ≤ r)
    (hs : t*d ≤ (Icc l r).card) :
    ∃ y, block y d t ⊆ block a d k ∩ Icc l r := by
  rw [Nat.card_Icc] at hs
  have eq : (k-1)*d = (k-t)*d+(t-1)*d := by
    rw [← Nat.add_mul,show k-t+(t-1)=k-1 by omega]
  have et : t*d = (t-1)*d+d := by
    rw [← Nat.succ_mul,show (t-1).succ=t by omega]
  have index : ∃ i ≤ k-t, l ≤ a+i*d ∧ a+i*d+(t-1)*d ≤ r := by
    by_cases h : l ≤ a
    · exact ⟨0,Nat.zero_le _,by simp only [zero_mul,add_zero]; omega,by simp only [zero_mul,add_zero]; omega⟩
    let i := (l-a-1)/d
    have e : i*d ≤ l-a-1 := Nat.div_mul_le_self _ _
    have e' : l-a-1 < (i+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
    rw [Nat.succ_mul] at e'
    refine ⟨i+1,?_,by rw [Nat.succ_mul]; omega,by rw [Nat.succ_mul]; omega⟩
    exact (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
  obtain ⟨i,hi,h₁,h₂⟩ := index
  refine ⟨a+i*d,?_⟩
  intro x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  have h := mem_range.mp hj
  have := Nat.mul_le_mul_right d (show j ≤ t-1 by omega)
  exact mem_inter.mpr ⟨mem_image.mpr ⟨i+j,mem_range.mpr (by omega),by rw [Nat.add_mul,add_assoc]⟩,
    mem_Icc.mpr ⟨by omega,by omega⟩⟩

theorem CoreAt.label (hF : Admissible n F) (ha : A ∈ crookedMembers F)
    (g : CoreAt A P d u) : (A \ P).Nonempty := by
  by_contra he
  have eq := Subset.antisymm g.sub (show A ⊆ P from fun t ht =>
    Classical.byContradiction fun h => he ⟨t,mem_sdiff.mpr ⟨ht,h⟩⟩)
  rw [eq] at g
  obtain ⟨t,ht⟩ := nonempty_iff_ne_empty.mpr (hF.1.2 A (mem_filter.mp ha).1)
  exact (mem_filter.mp ha).2 (full_track_ap g.pos le_rfl ht (g.line t ht))

theorem CoreAt.nonfar_cut (hF : Admissible n F) (ha : A ∈ crookedMembers F)
    (g : CoreAt A (block a d k) d u) (h : IntervalFrame n c S l r)
    (hs : S ⊆ ordinaryRows F) (ht : t = cliqueWidth d u)
    (hw : w = (t-1)*d) (hk : 2*t ≤ k+1) (hlen : ∀ I ∈ S, t*d ≤ I.card)
    (hl : ∃ I ∈ S, l I+w ≤ a+(k-1)*d) (hr : ∃ I ∈ S, a+w ≤ r I) :
    ∃ x ∈ A \ block a d k, CutLabel S l r c w x := by
  have h₂ : 2 ≤ t := by rw [ht]; exact Nat.le_add_right _ _
  have hf := (mem_filter.mp ha).1
  have span : a+w+w ≤ a+(k-1)*d := by
    rw [hw,add_assoc,← Nat.add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  refine h.witness (g.label hF ha) span hl hr ?_ ?_
  · intro I hi hdis
    obtain ⟨x,hx⟩ := admissible_members_meet hF hf (mem_filter.mp (hs hi)).1
    obtain ⟨hx,hm⟩ := mem_inter.mp hx
    have hp : x ∈ block a d k := by
      by_contra he
      exact disjoint_left.mp hdis (mem_sdiff.mpr ⟨hx,he⟩) hm
    rw [h.rep I hi] at hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    have := Nat.mul_le_mul_right d (show i ≤ k-1 by have := mem_range.mp hi; omega)
    have := mem_Icc.mp hm
    omega
  · intro I hi he he'
    have hne : A ≠ I := fun eq => (mem_filter.mp ha).2 (eq.symm ▸ interval_ap hF (hs hi))
    have hi' := hlen I hi
    rw [h.rep I hi] at hi'
    rw [hw] at he he'
    obtain ⟨y,hy⟩ := wide_block g.pos h₂ (by omega : t ≤ k) he he' hi'
    have hy' : block y d t ⊆ I := by rw [h.rep I hi]; exact hy.trans inter_subset_right
    rw [ht] at hy hy'
    exact g.width_excludes (Subset.refl _) (hF.1.1.2 _ hf _ (mem_filter.mp (hs hi)).1 hne)
      (hy.trans inter_subset_left) hy'

#print axioms IntervalFrame.witness
#print axioms wide_block
#print axioms CoreAt.label
#print axioms CoreAt.nonfar_cut
end Erdos272.Nonstarred.Cutoff820.AllOrders
