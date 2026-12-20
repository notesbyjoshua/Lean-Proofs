import Nonstarred.Cutoff820.AllOrders.BlockCount

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

/-- The pitch-dependent threshold t in L of direct.cpp and bridge.cpp. -/
def cliqueWidth (d u : ℕ) :=
  2 + ((Icc 2 (u+1)).filter (fun q => q ∣ d)).sup (fun q => u/(q-1))

variable {A B P Q : Finset ℕ} {d u x q : ℕ}

theorem width_gap (hq : 2 ≤ q) (hd : q ∣ d) :
    u < (cliqueWidth d u - 1)*(q-1) := by
  have hl : 2 ≤ cliqueWidth d u := Nat.le_add_right _ _
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < q-1)).mp
  by_cases hh : q ≤ u+1
  · have hm : 2+u/(q-1) ≤ cliqueWidth d u := Nat.add_le_add_left
      (le_sup (f := fun r => u/(r-1)) (mem_filter.mpr ⟨mem_Icc.mpr ⟨hq,hh⟩,hd⟩)) _
    omega
  rw [Nat.div_eq_of_lt (by omega : u < q-1)]
  omega

theorem CoreAt.width_trace (h : CoreAt A P d u) (hb : B ⊆ A) (hap : NonemptyAP B)
    (hx : x ∈ P ∩ B) (hy : x+d ∈ B) (hsize : cliqueWidth d u ≤ (P ∩ B).card) :
    B ⊆ P := by
  obtain ⟨e,he,hl⟩ := line_of_ap hap
  have hd := h.pos
  obtain ⟨hxp,hxb⟩ := mem_inter.mp hx
  have hdv : e ∣ d := by
    have hh := (Nat.modEq_iff_dvd' (Nat.le_add_right x d)).mp (hl x hxb _ hy).residue
    simpa using hh
  by_cases eq : d = e
  · subst e
    rw [← h.full hxp]
    exact line_component hb hl hxb
  obtain ⟨q,hq⟩ := hdv
  have hq2 : 2 ≤ q := by
    by_contra! hh
    interval_cases q <;> simp_all
  have hc := spacing hl he (show 0 < q by omega)
    (show P ∩ B ⊆ B from inter_subset_right) (fun i hi j hj => by
      rw [← hq]
      exact (h.line i (mem_inter.mp hi).1 j (mem_inter.mp hj).1).residue)
  have hh := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mp hc
  have hm := card_le_card (show B \ (P ∩ B) ⊆ A \ P from by
    intro t ht
    obtain ⟨a,b⟩ := mem_sdiff.mp ht
    exact mem_sdiff.mpr ⟨hb a,fun h' => b (mem_inter.mpr ⟨h',a⟩)⟩)
  have hs := card_sdiff_add_card_eq_card (show P ∩ B ⊆ B from inter_subset_right)
  have ht := hm.trans h.loss
  have heq := Nat.sub_add_cancel (show 1 ≤ B.card+q by omega)
  have hdq : q ∣ d := ⟨e,by rw [hq,mul_comm]⟩
  have hw := (width_gap (u := u) hq2 hdq).trans_le
    (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hsize 1))
  have hc2 : 2 ≤ (P ∩ B).card := (Nat.le_add_right _ _).trans hsize
  exfalso
  rw [Nat.sub_mul,Nat.mul_sub,one_mul,mul_one] at hw
  omega

theorem CoreAt.width_excludes (h : CoreAt A P d u) (hq : Q ⊆ B)
    (hap : NonemptyAP (A ∩ B)) (hp : block x d (cliqueWidth d u) ⊆ P)
    (hb : block x d (cliqueWidth d u) ⊆ Q) : Disjoint (A \ P) B := by
  have sub : block x d (cliqueWidth d u) ⊆ P ∩ (A ∩ B) :=
    subset_inter hp (subset_inter (hp.trans h.sub) (hb.trans hq))
  have hl : 2 ≤ cliqueWidth d u := Nat.le_add_right _ _
  have hs := card_le_card sub
  rw [block_card _ _ h.pos] at hs
  have hh := h.width_trace inter_subset_left hap
    (show x ∈ P ∩ (A ∩ B) from sub (mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩))
    (mem_inter.mp (sub (mem_image.mpr ⟨1,mem_range.mpr (by omega),by simp⟩))).2 hs
  exact disjoint_left.mpr fun z hz hz' =>
    (mem_sdiff.mp hz).2 (hh (mem_inter.mpr ⟨(mem_sdiff.mp hz).1,hz'⟩))

#print axioms width_gap
#print axioms CoreAt.width_trace
#print axioms CoreAt.width_excludes
end Erdos272.Nonstarred.Cutoff820.AllOrders

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

theorem finite_clique {n d u x : ℕ} {F C : Finset (Finset ℕ)} (hF : Admissible n F)
    (hc : C ⊆ crookedMembers F) (P : Finset ℕ → Finset ℕ)
    (hk : ∀ A ∈ C, CoreAt A (P A) d u)
    (hw : ∀ A ∈ C, block x d (cliqueWidth d u) ⊆ P A) :
    C.card ≤ n - cliqueWidth d u := by
  rcases C.eq_empty_or_nonempty with e|⟨B,hb⟩
  · simp [e]
  let W := block x d (cliqueWidth d u)
  have hf : C ⊆ F := hc.trans (filter_subset _ _)
  have board (A) (ha : A ∈ C) : A ⊆ Icc 1 n :=
    fun _ ht => mem_Icc.mpr (hF.1.1.1 A (hf ha) _ ht)
  have lab (A) (ha : A ∈ C) : ∃ t, t ∈ A \ P A := by
    by_contra! h
    have eq := Subset.antisymm (hk A ha).sub (show A ⊆ P A from fun t ht =>
      Classical.byContradiction fun he => h t (mem_sdiff.mpr ⟨ht,he⟩))
    have g := hk A ha
    rw [eq] at g
    obtain ⟨t,ht⟩ := nonempty_iff_ne_empty.mpr (hF.1.2 A (hf ha))
    exact (mem_filter.mp (hc ha)).2 (full_track_ap g.pos le_rfl ht (g.line t ht))
  choose! z hz using lab
  have sub : W ⊆ Icc 1 n := (hw B hb).trans ((hk B hb).sub.trans (board B hb))
  have eq : (Icc 1 n \ W).card = n-cliqueWidth d u := by
    rw [card_sdiff sub,Nat.card_Icc,Nat.add_sub_cancel,block_card _ _ (hk B hb).pos]
  rw [← eq]
  apply card_le_card_of_injOn z
  · intro A ha
    obtain ⟨ht,he⟩ := mem_sdiff.mp (hz A ha)
    exact mem_sdiff.mpr ⟨board A ha ht,fun hw' => he (hw A ha hw')⟩
  intro A ha D hd he
  by_contra ne
  have h := (hk A ha).width_excludes (hk D hd).sub
    (hF.1.1.2 A (hf ha) D (hf hd) ne) (hw A ha) (hw D hd)
  apply disjoint_left.mp h (hz A ha)
  rw [he]
  exact (mem_sdiff.mp (hz D hd)).1

#print axioms finite_clique
end Erdos272.Nonstarred.Cutoff820.AllOrders
