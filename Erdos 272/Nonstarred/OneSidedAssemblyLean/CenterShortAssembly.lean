import Nonstarred.OneSidedAssemblyLean.CenterShortReduction
import Nonstarred.OneSidedAssemblyLean.CenterShortShallow
import Nonstarred.OneSidedAssemblyLean.CenterShortCharges

namespace Erdos272.Nonstarred

open Finset

def OwnsExceptionalPair (n c t : ℕ) (A : Finset ℕ) : Prop :=
  ∃ x y, RootPairDefect A c x y ∧ ExceptionalPairShape n c t {x,y}

structure ShortAnchorData (A : Finset ℕ) (c b h : ℕ) where
  core : Finset ℕ
  start : ℕ
  step : ℕ
  len : ℕ
  subset : core ⊆ A
  step_pos : 0 < step
  representation : ∀ z, z ∈ core ↔ ∃ i < len, z = start+i*step
  outside_residue : ∀ z ∈ A \ core, z % step ≠ start % step
  outside_defect : ∀ z ∈ A \ core, RootPairDefect A c (min b z) (max b z)
  longest_if_shallow : (A \ core).card ≤ h → LongestAPCore A core

def ShortAnchorPrinciple (n t h : ℕ) : Prop :=
  ∀ A : Finset ℕ, ∀ c b : ℕ, A ⊆ Icc 1 n → ¬NonemptyAP A → A.card ≤ t → 3*h+3 ≤ A.card →
    c ∈ A → b ∈ A → b ≠ c → ¬OwnsExceptionalPair n c t A →
    Nonempty (ShortAnchorData A c b h)

theorem short_family_bound_from_anchor_principle {n : ℕ} {F : Finset (Finset ℕ)}
    (hn : 1220000 ≤ n) (hF : Admissible n F)
    (hshort : ∀ c ∈ Icc 1 n, ∃ B ∈ F, c ∉ B ∧ B.card ≤ centerShortAvoider n)
    {A₀ : Finset ℕ} (hA₀ : A₀ ∈ crookedMembers F)
    (hmin : ∀ A ∈ crookedMembers F, A₀.card ≤ A.card)
    (hm₀ : centerMinimumSize n < (A₀.card : ℝ)) (hmv : A₀.card ≤ centerShortAvoider n)
    (hanc : ShortAnchorPrinciple n (centerShortFamily n) (11*A₀.card/200)) :
    (((crookedMembers F).filter fun A => A.card ≤ centerShortFamily n).card : ℝ) ≤
      centerShortBudget n A₀.card := by
  classical
  let m := A₀.card
  let v := centerShortAvoider n
  let t := centerShortFamily n
  let h := 11*m/200
  let L := m-1-2*h
  let N : ℝ := n
  let S := (crookedMembers F).filter fun A => A.card ≤ t
  let E := fun c => S.filter (OwnsExceptionalPair n c t)
  let Z := A₀.biUnion E
  let G := S \ Z
  have hS : S ⊆ F := fun _ hA => (mem_filter.mp (mem_filter.mp hA).1).1
  have hA₀F := (mem_filter.mp hA₀).1
  have hground (A : Finset ℕ) (hA : A ∈ F) : A ⊆ Icc 1 n :=
    fun _ hz => mem_Icc.mpr (hF.1.1.1 A hA _ hz)
  have hZ : Z ⊆ S := by
    intro A hA
    obtain ⟨c,_,hcA⟩ := mem_biUnion.mp hA
    exact (mem_filter.mp hcA).1
  have hZcount : (Z.card : ℝ) ≤ (m : ℝ)*N*centerShortExceptions n := by
    have hp (c : ℕ) (hc : c ∈ A₀) : ((E c).card : ℝ) ≤ N*centerShortExceptions n := by
      have ht : 120 ≤ t := (center_uniform_bootstrap_margins hn).2.2.1
      exact bounded_all_exceptional_owners ht hF (hground A₀ hA₀F hc) hS
    have hbi : (Z.card : ℝ) ≤ ∑ c ∈ A₀, ((E c).card : ℝ) := by
      exact_mod_cast (show Z.card ≤ _ from card_biUnion_le)
    refine hbi.trans ?_
    have hh := sum_le_sum hp
    rw [sum_const,nsmul_eq_mul] at hh
    simpa only [m,mul_assoc] using hh
  have hexB (c : ℕ) : ∃ B : Finset ℕ, c ∈ A₀ → B ∈ F ∧ c ∉ B ∧ B.card ≤ v := by
    by_cases hc : c ∈ A₀
    · obtain ⟨B,hBF,hBc,hBv⟩ := hshort c (hground A₀ hA₀F hc)
      exact ⟨B,fun _ => ⟨hBF,hBc,hBv⟩⟩
    · exact ⟨∅,fun h => (hc h).elim⟩
  choose B hB using hexB
  obtain ⟨hfloor,hL,_,_,_⟩ := center_short_floor_bounds hn hm₀.le
  have hex (A : Finset ℕ) : ∃ c b : ℕ, A ∈ G →
      c ∈ A₀ ∧ b ∈ B c ∧ Nonempty (ShortAnchorData A c b h) := by
    by_cases hA : A ∈ G
    · obtain ⟨hAS,hAZ⟩ := mem_sdiff.mp hA
      have hAF := hS hAS
      obtain ⟨c,hc⟩ := admissible_pair_meets hF hA₀F hAF
      obtain ⟨hc₀,hcA⟩ := mem_inter.mp hc
      obtain ⟨b,hb⟩ := admissible_pair_meets hF hAF (hB c hc₀).1
      obtain ⟨hbA,hbB⟩ := mem_inter.mp hb
      have hbc : b ≠ c := fun he => (hB c hc₀).2.1 (he ▸ hbB)
      have hno : ¬ OwnsExceptionalPair n c t A := fun he =>
        hAZ (mem_biUnion.mpr ⟨c,hc₀,mem_filter.mpr ⟨hAS,he⟩⟩)
      exact ⟨c,b,fun _ => ⟨hc₀,hbB,hanc A c b (hground A hAF)
        (mem_filter.mp (mem_filter.mp hAS).1).2 (mem_filter.mp hAS).2
        (hfloor.trans (hmin A (mem_filter.mp hAS).1)) hcA hbA hbc hno⟩⟩
    · exact ⟨0,0,fun h => (hA h).elim⟩
  choose c b hab using hex
  let data (A : Finset ℕ) (hA : A ∈ G) : ShortAnchorData A (c A) (b A) h :=
    Classical.choice (hab A hA).2.2
  let P := fun A => if hA : A ∈ G then (data A hA).core else ∅
  let a := fun A => if hA : A ∈ G then (data A hA).start else 0
  let d := fun A => if hA : A ∈ G then (data A hA).step else 0
  let k := fun A => if hA : A ∈ G then (data A hA).len else 0
  let D := G.filter fun A => h+1 ≤ (A \ P A).card
  let Q := G \ D
  have hGF : G ⊆ F := sdiff_subset.trans hS
  have hD : D ⊆ G := filter_subset _ _
  have hQ : Q ⊆ G := sdiff_subset
  have hDcountN := short_private_anchor_charge hF (hD.trans hGF) (show A₀.card ≤ m from le_rfl)
    B (fun c hc => (hB c hc).2.2) c b (fun A => A \ P A)
    (fun A hA => (hab A (hD hA)).1) (fun A hA => (hab A (hD hA)).2.1)
    (fun _ hA => (mem_filter.mp hA).2) (fun A hA z hz => by
      have hg := hD hA
      have hp := (data A hg).outside_defect z
      simpa only [P,dif_pos hg] using hp (by simpa only [P,dif_pos hg] using hz))
  have hDcount : (D.card : ℝ) ≤ (m : ℝ)*v*N/((h : ℝ)+1) := by
    apply (le_div_iff₀ (by positivity)).mpr
    dsimp [N]
    exact_mod_cast hDcountN
  have hclose (A : Finset ℕ) (hA : A ∈ Q) : (A \ P A).card ≤ h := by
    by_contra! hh
    exact (mem_sdiff.mp hA).2 (mem_filter.mpr ⟨hQ hA,hh⟩)
  have hcore (A : Finset ℕ) (hA : A ∈ Q) : LongestAPCore A (P A) := by
    have hg := hQ hA
    simpa only [P,dif_pos hg] using (data A hg).longest_if_shallow
      (by simpa only [P,dif_pos hg] using hclose A hA)
  have hrep (A : Finset ℕ) (hA : A ∈ Q) (z : ℕ) :
      z ∈ P A ↔ ∃ i < k A, z = a A+i*d A := by
    have hg := hQ hA
    simpa only [P,a,d,k,dif_pos hg] using (data A hg).representation z
  have hd (A : Finset ℕ) (hA : A ∈ Q) : 0 < d A := by
    have hg := hQ hA
    simpa only [d,dif_pos hg] using (data A hg).step_pos
  have hk (A : Finset ℕ) (hA : A ∈ Q) : (P A).card = k A := by
    have hp : P A = (range (k A)).image (fun i => a A+i*d A) := by
      ext z
      simp only [hrep A hA,mem_image,mem_range]
      exact exists_congr fun _ => and_congr_right fun _ => eq_comm
    rw [hp,card_image_of_injective,card_range]
    intro i j he
    exact (Nat.mul_left_inj (hd A hA).ne').mp (Nat.add_left_cancel he)
  have hT : v ≤ t := (center_uniform_bootstrap_margins hn).2.2.2.1
  have hQcount := shallow_short_family_count (by omega : 0 < n) hF (hQ.trans hGF) hL
    (show L ≤ t from (show L ≤ m by dsimp [L]; omega).trans (hmv.trans hT)) P a d k
    hcore hrep (fun A hA => (mem_filter.mp (mem_sdiff.mp (hQ hA)).1).2) hclose
    (fun A hA => by
      have hh := hmin A (mem_filter.mp (mem_sdiff.mp (hQ hA)).1).1
      have hp := card_sdiff_add_card_eq_card (hcore A hA).1
      rw [hk A hA] at hp
      have hc := hclose A hA
      change (m-1-2*h)+h ≤ k A-1
      omega)
    (fun A hA => by
      have hh := hmin A (mem_filter.mp (mem_sdiff.mp (hQ hA)).1).1
      have hp := card_sdiff_add_card_eq_card (hcore A hA).1
      rw [hk A hA] at hp
      have hc := hclose A hA
      omega)
    (fun A hA => by
      by_cases he : (A \ P A).Nonempty
      · exact he
      exfalso
      have hAP := (hcore A hA).2.1
      have hh : A ⊆ P A := fun _ hz => by by_contra ht; exact he ⟨_,mem_sdiff.mpr ⟨hz,ht⟩⟩
      rw [subset_antisymm (hcore A hA).1 hh] at hAP
      exact (mem_filter.mp (mem_filter.mp (mem_sdiff.mp (hQ hA)).1).1).2 hAP)
    hd
    (fun A hA z hz => by
      have hg := hQ hA
      have hp := (data A hg).outside_residue z
      simpa only [a,d,dif_pos hg] using hp (by simpa only [P,dif_pos hg] using hz))
  have hp₁ : (G.card : ℝ)+(Z.card : ℝ) = S.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hZ
  have hp₂ : (Q.card : ℝ)+(D.card : ℝ) = G.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hD
  change (S.card : ℝ) ≤ centerShortBudget n m
  unfold centerShortBudget
  dsimp only
  linarith only [hp₁,hp₂,hZcount,hDcount,hQcount]

theorem exact_tail_from_short_anchor_principle (n : ℕ) (hn : 1220000 ≤ n)
    (hanc : ∀ h : ℕ, ShortAnchorPrinciple n (centerShortFamily n) h) :
    ExactValue n (n.choose 2+1) := by
  apply exact_tail_from_short_family_bound n hn
  intro F hF _ hshort A₀ hA₀ hmin hm₀ hmv
  exact short_family_bound_from_anchor_principle hn hF hshort hA₀ hmin hm₀ hmv (hanc _)

#print axioms short_family_bound_from_anchor_principle
#print axioms exact_tail_from_short_anchor_principle

end Erdos272.Nonstarred
