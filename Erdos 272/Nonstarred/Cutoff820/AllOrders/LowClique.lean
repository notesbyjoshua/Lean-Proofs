import Nonstarred.Cutoff820.AllOrders.FamilyPrices
import Nonstarred.Cutoff820.AllOrders.SieveLines

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical
variable {A B P Q : Finset ℕ} {d x y u n : ℕ}

theorem line_component (hp : P ⊆ A) (hl : Line P d) (hx : x ∈ P) :
    P ⊆ component A x d :=
  component_contains hp hl hx (dvd_refl d) (fun _ h => (hl x hx _ h).residue)

theorem component_same (hx : x ∈ A) (hy : y ∈ component A x d) :
    component A x d = component A y d := by
  have sub := line_component (filter_subset _ _) (component_line A x d) hy
  exact Subset.antisymm sub (line_component (filter_subset _ _) (component_line A y d)
    (sub (component_root hx d)))

structure CoreAt (A P : Finset ℕ) (d u : ℕ) : Prop where
  sub : P ⊆ A
  pos : 0 < d
  line : Line P d
  maximal : longest A ≤ P.card
  loss : (A \ P).card ≤ u

theorem CoreAt.full (h : CoreAt A P d u) (hx : x ∈ P) : component A x d = P :=
  (eq_of_subset_of_card_le (line_component h.sub h.line hx)
    ((component_cap (h.sub hx) h.pos).trans h.maximal)).symm

/-- An intersection containing a pitch edge and over u+1 core sites
cannot use a finer pitch. In particular it cannot contain any label of A. -/
theorem CoreAt.trace (h : CoreAt A P d u) (hb : B ⊆ A) (hap : NonemptyAP B)
    (hx : x ∈ P ∩ B) (hy : x+d ∈ B) (hsize : u+1 < (P ∩ B).card) : B ⊆ P := by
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
  have hmul := Nat.mul_le_mul_left ((P ∩ B).card-1) hq2
  have hh' := congrArg (fun t => t*q) (Nat.sub_add_cancel (show 1 ≤ (P ∩ B).card by omega))
  exfalso
  nlinarith only [hh,hmul,hh',heq,hs,ht,hsize,Nat.sub_add_cancel (show 1 ≤ (P ∩ B).card by omega)]

def SharedBlock (P Q : Finset ℕ) (d u : ℕ) : Prop :=
  u+1 < (P ∩ Q).card ∧ ∃ x ∈ P ∩ Q, x+d ∈ P ∩ Q

theorem CoreAt.excludes (h : CoreAt A P d u) (hq : Q ⊆ B)
    (hap : NonemptyAP (A ∩ B)) (hs : SharedBlock P Q d u) :
    Disjoint (A \ P) B := by
  obtain ⟨hs,x,hx,hy⟩ := hs
  have sub : P ∩ Q ⊆ P ∩ (A ∩ B) := by
    intro z hz
    obtain ⟨a,b⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨a,mem_inter.mpr ⟨h.sub a,hq b⟩⟩
  have hh := h.trace inter_subset_left hap (sub hx) (mem_inter.mp (sub hy)).2
    (hs.trans_le (card_le_card sub))
  exact disjoint_left.mpr fun z hz hb =>
    (mem_sdiff.mp hz).2 (hh (mem_inter.mpr ⟨(mem_sdiff.mp hz).1,hb⟩))

theorem clique_labels {F C : Finset (Finset ℕ)} (hF : Admissible n F)
    (hc : C ⊆ crookedMembers F) (core : Finset ℕ → Finset ℕ)
    (hk : ∀ A ∈ C, CoreAt A (core A) d u)
    (hs : ∀ A ∈ C, ∀ B ∈ C, A ≠ B → SharedBlock (core A) (core B) d u)
    (U : Finset ℕ) (hu : ∀ A ∈ C, A \ core A ⊆ U) :
    C.card ≤ ∑ A ∈ C, (A \ core A).card ∧ (∑ A ∈ C, (A \ core A).card) ≤ U.card := by
  have hf : C ⊆ F := hc.trans (filter_subset _ _)
  constructor
  · have hpos (A) (ha : A ∈ C) : 1 ≤ (A \ core A).card := by
      by_contra! he
      have eq := eq_of_subset_of_card_le (hk A ha).sub
        (by have := card_sdiff_add_card_eq_card (hk A ha).sub; omega)
      have hh := hk A ha
      rw [eq] at hh
      obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr (hF.1.2 A (hf ha))
      exact (mem_filter.mp (hc ha)).2
        (full_track_ap hh.pos le_rfl hx (hh.line x hx))
    simpa using sum_le_sum hpos
  · rw [← card_sigma]
    apply card_le_card_of_injOn (fun p : Σ _ : Finset ℕ, ℕ => p.2)
    · rintro ⟨A,t⟩ h
      exact hu A (mem_sigma.mp h).1 (mem_sigma.mp h).2
    · rintro ⟨A,t⟩ h ⟨B,z⟩ g he
      change t = z at he
      subst z
      obtain ⟨ha,ht⟩ := mem_sigma.mp h
      obtain ⟨hb,hz⟩ := mem_sigma.mp g
      by_cases e : A = B
      · subst B; rfl
      exact (disjoint_left.mp ((hk A ha).excludes (hk B hb).sub
        (hF.1.1.2 A (hf ha) B (hf hb) e) (hs A ha B hb e)) ht (mem_sdiff.mp hz).1).elim

#print axioms clique_labels
end Erdos272.Nonstarred.Cutoff820.AllOrders
