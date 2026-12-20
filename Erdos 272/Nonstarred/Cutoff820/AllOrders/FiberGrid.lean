import Nonstarred.Cutoff820.AllOrders.FiberFar

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber
open Finset
open scoped Classical

variable {n w ρ b M : ℕ} {S : Finset (Finset ℕ)} {f g : Finset ℕ → ℕ}

/-- Positions in the grid start at zero. Endpoint tests use board coordinates.
A label beyond every occupied end is allowed. -/
def RightCut (S : Finset (Finset ℕ)) (f g : Finset ℕ → ℕ) (b w x : ℕ) : Prop :=
  b+w < x ∧ (∀ I ∈ S, f I < x) ∧ ∃ r, b ≤ r ∧
    (∀ I ∈ S, g I < x → f I ≤ r) ∧ (∀ I ∈ S, x ≤ g I → r < f I+w)

noncomputable def rights (S : Finset (Finset ℕ)) (f g : Finset ℕ → ℕ) (n b w : ℕ) :=
  (range (n+1-b)).filter fun x => RightCut S f g b w (b+x)

theorem prefix_sites {T : Finset ℕ} {i e F : ℕ} (h : i ≤ e)
    (ht : ∀ x ∈ T, i < x ∧ w < x) (he : w ≤ e)
    (hl : w ≤ i → F ≤ (Ico i (e+1) \ T).card) :
    (if i < w then w+1 else i+F) ≤ (range (e+1) \ T).card := by
  split
  · have hs : range (w+1) ⊆ range (e+1) \ T := by
      intro x hx
      have := mem_range.mp hx
      exact mem_sdiff.mpr ⟨mem_range.mpr (by omega),fun h' => by have := ht x h'; omega⟩
    simpa using card_le_card hs
  next hi =>
    let U := Ico i (e+1) \ T
    have hs : range i ∪ U ⊆ range (e+1) \ T := by
      intro x hx
      rcases mem_union.mp hx with ha|ha
      · have := mem_range.mp ha
        exact mem_sdiff.mpr ⟨mem_range.mpr (by omega),fun h' => by have := ht x h'; omega⟩
      exact mem_sdiff.mpr ⟨mem_range.mpr (mem_Ico.mp (mem_sdiff.mp ha).1).2,(mem_sdiff.mp ha).2⟩
    have hd : Disjoint (range i) U := disjoint_left.mpr fun _ hx hy =>
      (not_le_of_gt (mem_range.mp hx)) (mem_Ico.mp (mem_sdiff.mp hy).1).1
    have hh := card_le_card hs
    rw [card_union_of_disjoint hd,card_range] at hh
    exact (Nat.add_le_add_left (hl (by omega)) i).trans hh

set_option maxHeartbeats 900000 in
theorem grid_bound (hb : ρ < b) (hs : S.Nonempty)
    (hends : ∀ I ∈ S, b ≤ f I ∧ f I+w ≤ g I ∧ g I ≤ n)
    (hinj : ∀ I ∈ S, ∀ J ∈ S, f I = f J → g I = g J → I = J)
    (hcharge : ∀ I ∈ S, b+w ≤ f I →
      M ≤ (b-1) + (rights S f g n b w).card +
        (Ico (f I-b) (g I-b+1) \ rights S f g n b w).card) :
    S.card ≤ w*(n-ρ-w)+tri (n+1-M-w) := by
  let N := n+1-b
  let T := rights S f g n b w
  let V := fun i => (S.filter fun I => f I-b = i).image (fun I => g I-b)
  have hv (i e : ℕ) (he : e ∈ V i) : ∃ I ∈ S, f I-b = i ∧ g I-b = e := by
    obtain ⟨I,hI,rfl⟩ := mem_image.mp he
    exact ⟨I,(mem_filter.mp hI).1,(mem_filter.mp hI).2,rfl⟩
  have hsub : T ⊆ range N := filter_subset _ _
  have cut (x) (hx : x ∈ T) : RightCut S f g b w (b+x) := (mem_filter.mp hx).2
  choose! r hr h₀ h₁ using fun x hx => (cut x hx).2.2
  have hw : w+T.card ≤ N := by
    obtain ⟨I,hi⟩ := hs
    have := hends I hi
    have ht : T ⊆ Ico w N := fun x hx =>
      mem_Ico.mpr ⟨by have := (cut x hx).1; omega,mem_range.mp (hsub hx)⟩
    have hh := card_le_card ht
    rw [Nat.card_Ico] at hh
    unfold N at *
    omega
  have hc : S.card ≤ ∑ i ∈ range N, (V i).card := by
    rw [← card_sigma]
    apply card_le_card_of_injOn (fun I => (⟨f I-b,g I-b⟩ : Σ _ : ℕ, ℕ))
    · intro I hi
      have := hends I hi
      exact mem_sigma.mpr ⟨mem_range.mpr (by change f I-b < n+1-b; omega),
        mem_image.mpr ⟨I,mem_filter.mpr ⟨hi,rfl⟩,rfl⟩⟩
    · intro I hi J hj e
      have he : f I-b = f J-b := congrArg Sigma.fst e
      have he' : g I-b = g J-b := congrArg (fun p : Σ _ : ℕ, ℕ => p.2) e
      have := hends I hi
      have := hends J hj
      exact hinj I hi J hj (by omega) (by omega)
  have hbn : b ≤ n := by
    obtain ⟨J,hj⟩ := hs
    have := hends J hj
    omega
  let F := M - (b-1) - T.card
  apply hc.trans
  refine far_sum (R := fun x => r x-b) (F := F) hsub hw
    (by unfold N; omega) (by unfold N F; omega) ?_ ?_ ?_ ?_
  · intro i _ e he
    obtain ⟨I,hi,rfl,rfl⟩ := hv i e he
    have := hends I hi
    exact mem_range.mpr (by unfold N; omega)
  · intro i _ e he x hx hlt
    obtain ⟨I,hi,rfl,rfl⟩ := hv i e he
    exact Nat.sub_le_sub_right (h₀ x hx I hi (by omega)) _
  · intro i _ e he x hx hle
    obtain ⟨I,hi,rfl,rfl⟩ := hv i e he
    have := hends I hi
    have := h₁ x hx I hi (by omega)
    have := hr x hx
    change r x-b < f I-b+w
    omega
  · intro i _ e he
    obtain ⟨I,hi,rfl,rfl⟩ := hv i e he
    have := hends I hi
    refine prefix_sites (by omega) (fun x hx => ?_) (by omega) ?_
    · have := (cut x hx).1
      have := (cut x hx).2.1 I hi
      omega
    intro hl
    have hh := hcharge I hi (by omega)
    unfold F T
    omega

end Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber
