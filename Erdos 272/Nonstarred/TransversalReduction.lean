import Nonstarred.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace Erdos272.Nonstarred

open Finset

def Transversal (F : Finset (Finset ℕ)) (T : Finset ℕ) : Prop :=
  ∀ A ∈ F, (T ∩ A).Nonempty

def Compressed (F : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, ∀ T : Finset ℕ, T ⊂ A → T.Nonempty →
    (∀ B ∈ F, B ≠ A → NonemptyAP (T ∩ B)) → T ∈ F

theorem transversal_pair_mem_of_subset {F : Finset (Finset ℕ)} {T A : Finset ℕ}
    (hF : Compressed F) (hT : Transversal F T) (hc : T.card = 2)
    (hA : A ∈ F) (hsub : T ⊆ A) : T ∈ F := by
  by_cases he : T = A
  · exact he.symm ▸ hA
  refine hF A hA T (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,he⟩)
    (card_pos.mp (by omega)) ?_
  intro B hB _
  exact nonemptyAP_of_card_le_two (hT B hB)
    ((card_le_card (inter_subset_left : T ∩ B ⊆ T)).trans hc.le)

theorem disjoint_transversal_pair_card_inter {F : Finset (Finset ℕ)} {T U : Finset ℕ}
    (hF : Compressed F) (hT : Transversal F T) (hU : Transversal F U)
    (hc : T.card = 2) (hd : Disjoint T U) {A : Finset ℕ} (hA : A ∈ F) :
    (T ∩ A).card = 1 := by
  have hpos : 0 < (T ∩ A).card := card_pos.mpr (hT A hA)
  have hle : (T ∩ A).card ≤ 2 := (card_le_card inter_subset_left).trans hc.le
  by_contra hne
  have he : T ∩ A = T := eq_of_subset_of_card_le inter_subset_left (by omega)
  have hsub : T ⊆ A := he ▸ inter_subset_right
  have hTF := transversal_pair_mem_of_subset hF hT hc hA hsub
  have hnon := hU T hTF
  rw [disjoint_iff_inter_eq_empty.mp hd.symm] at hnon
  exact not_nonempty_empty hnon

theorem at_most_one_pair_of_disjoint_transversals {n : ℕ} {F : Finset (Finset ℕ)}
    {T U : Finset ℕ} (hF : Admissible n F) (hcomp : Compressed F)
    (hT : Transversal F T) (hU : Transversal F U) (ht : T.card = 2) (hu : U.card = 2)
    (hdis : Disjoint T U) {A B : Finset ℕ} (hA : A ∈ F) (hB : B ∈ F)
    (hAc : A.card = 2) (hBc : B.card = 2) : A = B := by
  by_contra hAB
  have hi : (A ∩ B).Nonempty :=
    nonempty_iff_ne_empty.mpr (nonemptyAP_ne_empty (hF.1.1.2 A hA B hB hAB))
  obtain ⟨x, hxA, hxB⟩ := hi.imp (fun _ h => mem_inter.mp h)
  have hs (C : Finset ℕ) (hC : C ∈ F) (hc : C.card = 2) : C ⊆ T ∪ U := by
    obtain ⟨a, haT, haC⟩ := (hT C hC).imp (fun _ h => mem_inter.mp h)
    obtain ⟨b, hbU, hbC⟩ := (hU C hC).imp (fun _ h => mem_inter.mp h)
    have hab : a ≠ b := fun he => (disjoint_left.mp hdis) haT (he.symm ▸ hbU)
    have he : ({a,b} : Finset ℕ) = C :=
      eq_of_subset_of_card_le (by simp [insert_subset_iff, haC, hbC])
        (by rw [hc, card_insert_of_not_mem (by simpa using hab)]; simp)
    rw [← he]
    exact (insert_subset_iff.mpr ⟨mem_union_left _ haT, singleton_subset_iff.mpr (mem_union_right _ hbU)⟩)
  have hx : x ∈ T ∪ U := hs A hA hAc hxA
  suffices main : ∀ (V : Finset ℕ), (∀ C ∈ F, (V ∩ C).card = 1) → x ∈ V →
      (∃ C ∈ F, x ∉ C) → False by
    obtain ⟨C, hC, hxC⟩ := hF.2 x
    rcases mem_union.mp hx with hxT | hxU
    · exact main T (fun _ hS => disjoint_transversal_pair_card_inter hcomp hT hU ht hdis hS)
        hxT ⟨C,hC,hxC⟩
    · exact main U (fun _ hS => disjoint_transversal_pair_card_inter hcomp hU hT hu hdis.symm hS)
        hxU ⟨C,hC,hxC⟩
  intro V hV hxV hno
  obtain ⟨C,hC,hxC⟩ := hno
  have extend (D : Finset ℕ) (hD : D ∈ F) (hcard : D.card = 2) (hxD : x ∈ D) :
      ∃ y ∈ D, y ≠ x ∧ y ∉ V ∧ D = {x,y} := by
    obtain ⟨y,hy,hyx⟩ := exists_mem_not_mem_of_card_lt_card
      (show ({x} : Finset ℕ).card < D.card by simp [hcard])
    have hyx' : y ≠ x := by simpa using hyx
    have he : ({x,y} : Finset ℕ) = D :=
      eq_of_subset_of_card_le (by simp [insert_subset_iff,hxD,hy])
        (by rw [hcard,card_insert_of_not_mem (by simpa using hyx'.symm)]; simp)
    refine ⟨y,hy,hyx',?_,he.symm⟩
    intro hyV
    have hsub : ({x,y} : Finset ℕ) ⊆ V ∩ D := by
      simp [insert_subset_iff,hxD,hy,hxV,hyV]
    have hh := card_le_card hsub
    rw [hV D hD, card_insert_of_not_mem (by simpa using hyx'.symm)] at hh
    simp at hh
  obtain ⟨u,huA,hux,huV,hAu⟩ := extend A hA hAc hxA
  obtain ⟨v,hvB,hvx,hvV,hBv⟩ := extend B hB hBc hxB
  have hvu : u ≠ v := fun h => hAB (hAu.trans (h ▸ hBv).symm)
  have hAC : A ≠ C := fun h => hxC (h ▸ hxA)
  have hBC : B ≠ C := fun h => hxC (h ▸ hxB)
  have uC : u ∈ C := by
    have h := nonempty_iff_ne_empty.mpr (nonemptyAP_ne_empty (hF.1.1.2 A hA C hC hAC))
    obtain ⟨z,hzA,hzC⟩ := h.imp (fun _ hz => mem_inter.mp hz)
    rw [hAu] at hzA
    rcases mem_insert.mp hzA with rfl | he
    · exact (hxC hzC).elim
    · rwa [← mem_singleton.mp he]
  have vC : v ∈ C := by
    have h := nonempty_iff_ne_empty.mpr (nonemptyAP_ne_empty (hF.1.1.2 B hB C hC hBC))
    obtain ⟨z,hzB,hzC⟩ := h.imp (fun _ hz => mem_inter.mp hz)
    rw [hBv] at hzB
    rcases mem_insert.mp hzB with rfl | he
    · exact (hxC hzC).elim
    · rwa [← mem_singleton.mp he]
  let W := if x ∈ T then U else T
  have hxW : x ∉ W := by
    dsimp [W]
    split
    · exact fun hxU => disjoint_left.mp hdis (by assumption) hxU
    · assumption
  have huW : u ∈ W := by
    have hmeet : (W ∩ A).Nonempty := by dsimp [W]; split <;> first | exact hU A hA | exact hT A hA
    obtain ⟨y,hyW,hyA⟩ := hmeet.imp (fun _ h => mem_inter.mp h)
    rw [hAu] at hyA
    rcases mem_insert.mp hyA with rfl | he
    · exact (hxW hyW).elim
    · rwa [← mem_singleton.mp he]
  have hvW : v ∈ W := by
    have hmeet : (W ∩ B).Nonempty := by dsimp [W]; split <;> first | exact hU B hB | exact hT B hB
    obtain ⟨y,hyW,hyB⟩ := hmeet.imp (fun _ h => mem_inter.mp h)
    rw [hBv] at hyB
    rcases mem_insert.mp hyB with rfl | he
    · exact (hxW hyW).elim
    · rwa [← mem_singleton.mp he]
  have hsub : ({u,v} : Finset ℕ) ⊆ W ∩ C := by simp [insert_subset_iff,huW,hvW,uC,vC]
  have hh := card_le_card hsub
  have hWone : (W ∩ C).card = 1 := by
    dsimp [W]
    split
    · exact disjoint_transversal_pair_card_inter hcomp hU hT hu hdis.symm hC
    · exact disjoint_transversal_pair_card_inter hcomp hT hU ht hdis hC
  rw [hWone,card_insert_of_not_mem (by simpa using hvu)] at hh
  simp at hh

private theorem pair_eq_of_mem {A : Finset ℕ} {x : ℕ} (hc : A.card = 2) (hx : x ∈ A) :
    ∃ y, y ≠ x ∧ A = {x,y} := by
  obtain ⟨y, hyA, hyx⟩ := exists_mem_not_mem_of_card_lt_card
    (show ({x} : Finset ℕ).card < A.card by simp [hc])
  have hne : y ≠ x := by simpa using hyx
  have he : ({x,y} : Finset ℕ) = A :=
    eq_of_subset_of_card_le (by simp [insert_subset_iff,hx,hyA])
      (by rw [hc,card_insert_of_not_mem (by simpa using hne.symm)]; simp)
  exact ⟨y,hne,he.symm⟩

theorem star_of_pairwise_intersecting_no_triangle {E : Finset (Finset ℕ)}
    (hne : E.Nonempty) (hcard : ∀ A ∈ E, A.card = 2)
    (hmeet : ∀ A ∈ E, ∀ B ∈ E, (A ∩ B).Nonempty)
    (htriangle : ∀ a b c : ℕ, a ≠ b → b ≠ c → c ≠ a →
      ({a,b} : Finset ℕ) ∈ E → ({b,c} : Finset ℕ) ∈ E → ({a,c} : Finset ℕ) ∈ E → False) :
    ∃ x : ℕ, ∀ A ∈ E, x ∈ A := by
  by_contra! hn
  obtain ⟨A,hA⟩ := hne
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (hcard A hA)
  obtain ⟨B,hB,haB⟩ := hn a
  obtain ⟨C,hC,hbC⟩ := hn b
  have hbB : b ∈ B := by
    obtain ⟨x,hx⟩ := hmeet {a,b} hA B hB
    obtain ⟨hx1,hxB⟩ := mem_inter.mp hx
    rcases mem_insert.mp hx1 with rfl | hx1
    · exact (haB hxB).elim
    · rwa [← mem_singleton.mp hx1]
  have haC : a ∈ C := by
    obtain ⟨x,hx⟩ := hmeet {a,b} hA C hC
    obtain ⟨hx1,hxC⟩ := mem_inter.mp hx
    rcases mem_insert.mp hx1 with rfl | hx1
    · exact hxC
    · exact (hbC (mem_singleton.mp hx1 ▸ hxC)).elim
  obtain ⟨u,hub,rfl⟩ := pair_eq_of_mem (hcard B hB) hbB
  obtain ⟨v,hva,rfl⟩ := pair_eq_of_mem (hcard C hC) haC
  obtain ⟨x,hx⟩ := hmeet {b,u} hB {a,v} hC
  obtain ⟨hxB,hxC⟩ := mem_inter.mp hx
  rcases mem_insert.mp hxB with rfl | hxB
  · exact (hbC hxC).elim
  rw [mem_singleton.mp hxB] at hxC
  rcases mem_insert.mp hxC with he | he
  · exact (haB (he ▸ mem_insert_of_mem (mem_singleton_self u))).elim
  · have huv := mem_singleton.mp he
    subst v
    exact htriangle a b u hab hub.symm hva hA hB hC

theorem five_term_counting_slack {actual capacity maxActual maxCapacity paths : ℕ}
    (hmax : maxActual ≤ paths) (hsum : actual ≤ capacity)
    (hgap : maxCapacity + actual ≤ maxActual + capacity) :
    2*actual + maxCapacity ≤ 2*capacity + paths ∧
    (2*actual + maxCapacity = 2*capacity + paths →
      actual = capacity ∧ maxCapacity = paths ∧ maxActual = paths) := by omega

theorem transversal_star_leaf_iff {F : Finset (Finset ℕ)} {c x : ℕ} :
    Transversal F {c,x} ↔ ∀ B ∈ F, c ∉ B → x ∈ B := by
  constructor
  · intro ht B hB hc
    obtain ⟨y, hy⟩ := ht B hB
    obtain ⟨hy, hyB⟩ := mem_inter.mp hy
    rcases mem_insert.mp hy with rfl | hy
    · exact (hc hyB).elim
    · rwa [← mem_singleton.mp hy]
  · intro ht B hB
    by_cases hc : c ∈ B
    · exact ⟨c, mem_inter.mpr ⟨mem_insert_self _ _, hc⟩⟩
    · have hx := ht B hB hc
      exact ⟨x, mem_inter.mpr ⟨by simp, hx⟩⟩

theorem large_missing_star_arithmetic {n : ℝ} (hn : 32 ≤ n) :
    (93*n^2 + 660*n + 212)/256 ≤ n*(n-1)/2 + 1 := by
  nlinarith [mul_nonneg (show 0 ≤ 35*n - 788 by linarith) (show 0 ≤ n by linarith)]

theorem interval_leaf_star_arithmetic {n : ℝ} (hn : 15 ≤ n) :
    27*n^2/64 + 3*n/4 - 3/4 ≤ n*(n-1)/2 + 1 := by
  nlinarith [mul_nonneg (show 0 ≤ n-15 by linarith) (show 0 ≤ 5*n-5 by linarith)]

#print axioms transversal_pair_mem_of_subset
#print axioms disjoint_transversal_pair_card_inter
#print axioms at_most_one_pair_of_disjoint_transversals
#print axioms star_of_pairwise_intersecting_no_triangle
#print axioms five_term_counting_slack
#print axioms transversal_star_leaf_iff
#print axioms large_missing_star_arithmetic
#print axioms interval_leaf_star_arithmetic

end Erdos272.Nonstarred
