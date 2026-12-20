import Nonstarred.Cutoff820.AllOrders.WeightedContacts

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Bridge
open Finset
open scoped Classical

variable {u v m d p q j : ℕ} {P A B U V : Finset ℕ} {S : Finset (Finset ℕ)}

abbrev Ticket := Σ _ : ℕ, ℕ ⊕ (ℕ × ℕ)

def tags (m b : ℕ) :=
  (m.primeFactors.filter fun p => p < b.minFac).disjSum
    ((b.primeFactors.erase m.minFac) ×ˢ range 2)

noncomputable def tickets (V : Finset ℕ) (u v m : ℕ) : Finset Ticket :=
  (layers V u v m).sigma fun d => tags m (m/d)

/-- The layer index in the program is the order m/d, whereas layers
in the geometric packing are indexed by their actual step d. -/
theorem ticket_budget (base : Base P u v m) (V : Finset ℕ) (j : ℕ) :
    j*(tickets V u v m).card ≤ (V \ P).card + bridgeCorrection j m := by
  let L := layers V u v m
  let f := fun b : ℕ => j*((tags m b).card) - b.totient
  have inj : Set.InjOn (fun d => m/d) (↑L : Set ℕ) := by
    intro x hx y hy he
    have h1 := Nat.div_div_self ((mem_layers base).mp (show x ∈ L from hx)).1 base.pos.ne'
    have h2 := Nat.div_div_self ((mem_layers base).mp (show y ∈ L from hy)).1 base.pos.ne'
    change m/x = m/y at he
    rw [he,h2] at h1
    exact h1.symm
  have sub : L.image (fun d => m/d) ⊆ (Icc 2 m).filter (fun b => b ∣ m) := by
    intro b hb
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hb
    obtain ⟨hd,hb,_⟩ := (mem_layers base).mp hd
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hb,Nat.div_le_self _ _⟩,Nat.div_dvd_of_dvd hd⟩
  have hcost := sum_le_sum_of_subset (f := f) sub
  rw [sum_image inj] at hcost
  have hh : ∑ d ∈ L, f (m/d) ≤ bridgeCorrection j m := by
    refine hcost.trans_eq ?_
    unfold bridgeCorrection
    apply sum_congr rfl
    intro b _
    simp only [f,tags,card_disjSum,card_product,card_range,mul_comm 2]
  have hv : ∑ d ∈ L, (m/d).totient ≤ (V \ P).card :=
    (layer_capacity base).trans (card_le_card (sdiff_subset_sdiff inter_subset_left (Subset.refl _)))
  rw [tickets,card_sigma,mul_sum]
  refine le_trans ?_ (Nat.add_le_add hv hh)
  rw [← sum_add_distrib]
  exact sum_le_sum (fun d _ => by dsimp [f]; omega)

/-- Unbilled rows are charged to disjoint sets outside the reserved board.
Every other row consumes at most j units of its own ticket. -/
theorem combine (base : Base P u v m) (hv : V ⊆ U) (hp : P ⊆ V)
    (w : Finset ℕ → ℕ) (hw : ∀ A ∈ S, w A ≤ j)
    (C : Finset ℕ → Ticket → Prop) (D : Finset ℕ → Finset ℕ)
    (hc : ∀ A ∈ S, ∀ k, C A k → k ∈ tickets V u v m)
    (hi : ∀ A ∈ S, ∀ B ∈ S, ∀ k, C A k → C B k → A = B)
    (hd : ∀ A ∈ S, (¬ ∃ k, C A k) → D A ⊆ U \ V ∧ w A ≤ (D A).card)
    (hj : ∀ A ∈ S, ∀ B ∈ S, (¬ ∃ k, C A k) → (¬ ∃ k, C B k) →
      ∀ z ∈ D A, z ∈ D B → A = B) :
    ∑ A ∈ S, w A ≤ (U \ P).card + bridgeCorrection j m := by
  let T := S.filter fun A => ∃ k, C A k
  have hT : T ⊆ S := filter_subset _ _
  have ex (A) : ∃ k, A ∈ T → C A k := by
    by_cases h : A ∈ T
    · obtain ⟨k,hk⟩ := (mem_filter.mp h).2
      exact ⟨k,fun _ => hk⟩
    exact ⟨⟨0,.inl 0⟩,fun ha => (h ha).elim⟩
  choose g hg using ex
  have ht : T.card ≤ (tickets V u v m).card :=
    card_le_card_of_injOn g (fun A h => hc A (hT h) _ (hg A h))
      (fun A ha B hb e => hi A (hT ha) B (hT hb) _ (hg A ha) (e.symm ▸ hg B hb))
  have h₁ : ∑ A ∈ T, w A ≤ (V \ P).card + bridgeCorrection j m := by
    have hle : ∑ A ∈ T, w A ≤ ∑ _ ∈ T, j := sum_le_sum fun A ha => hw A (hT ha)
    rw [sum_const,smul_eq_mul,mul_comm] at hle
    exact hle.trans ((Nat.mul_le_mul_left j ht).trans (ticket_budget base V j))
  have no (A) (h : A ∈ S \ T) : ¬∃ k, C A k :=
    fun h' => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,h'⟩)
  have rest (A) (h : A ∈ S \ T) := hd A (mem_sdiff.mp h).1 (no A h)
  have h₂ : ∑ A ∈ S \ T, w A ≤ (U \ V).card := by
    refine (sum_le_sum fun A h => (rest A h).2).trans ?_
    rw [← card_sigma]
    apply card_le_card_of_injOn (fun t : Σ _ : Finset ℕ, ℕ => t.2)
    · intro t ht
      obtain ⟨h,k⟩ := mem_sigma.mp ht
      exact (rest _ h).1 k
    · rintro ⟨A,z⟩ ha ⟨B,y⟩ hb he
      change z = y at he
      subst y
      obtain ⟨ha,hz⟩ := mem_sigma.mp ha
      obtain ⟨hb,hy⟩ := mem_sigma.mp hb
      have he := hj A (mem_sdiff.mp ha).1 B (mem_sdiff.mp hb).1 (no _ ha) (no _ hb) z hz hy
      subst B
      rfl
  have h₃ := sum_sdiff hT (f := w)
  have h₄ := card_sdiff_add_card_eq_card hv
  have h₅ := card_sdiff_add_card_eq_card hp
  have h₆ := card_sdiff_add_card_eq_card (hp.trans hv)
  omega

#print axioms ticket_budget
#print axioms combine
end Erdos272.Nonstarred.Cutoff820.AllOrders.Bridge
