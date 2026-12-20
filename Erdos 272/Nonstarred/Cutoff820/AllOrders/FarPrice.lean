import Nonstarred.Cutoff820.AllOrders.FarLines
import Nonstarred.Cutoff820.AllOrders.LossPrice
namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset DenseChecks
open scoped Classical
variable {P e : Finset ℕ} {g z : ℕ}

noncomputable def lostPairs (P : Finset ℕ) (z : ℕ) :=
  P.powersetCard 2 \ chargedPairs (insert z P) P z

private theorem lost_line (hzp : z ∉ P) (he : e ∈ lostPairs P z) :
    e ⊆ P ∧ e.card = 2 ∧ ∃ T ⊆ insert z P, ∃ d, 0 < d ∧ Line T d ∧ z ∈ T ∧ e ⊆ T := by
  obtain ⟨he,hn⟩ := mem_sdiff.mp he
  obtain ⟨hep,hc⟩ := mem_powersetCard.mp he
  have hne : z ∉ e := fun h => hzp (hep h)
  have hnot : ¬ ∀ T ⊆ insert z P, NonemptyAP T → ¬ insert z e ⊆ T := by
    intro h
    apply hn
    exact mem_filter.mpr ⟨he,mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset_insert z hep,by rw [card_insert_of_not_mem hne,hc]⟩,h⟩⟩
  push_neg at hnot
  obtain ⟨T,ht,hap,hsub⟩ := hnot
  obtain ⟨d,hd,hline⟩ := line_of_ap hap
  exact ⟨hep,hc,T,ht,d,hd,hline,insert_subset_iff.mp hsub⟩

private theorem off_loss (hl : Line P g) (hzp : z ∉ P)
    (hoff : ¬∀ x ∈ P, z ≡ x [MOD g]) : (lostPairs P z).card ≤ P.card := by
  have pair (e) (he : e ∈ lostPairs P z) :
      ∃ x y : ℕ, e = {x,y} ∧ y ∈ P ∧ e.sup id = y ∧ x+y = 2*z := by
    obtain ⟨hep,hc,T,ht,d,hd,hline,hz,het⟩ := lost_line hzp he
    obtain ⟨x,y,hxy,rfl⟩ := sorted_pair hc
    have hx := hep (show x ∈ ({x,y} : Finset ℕ) by simp)
    have hy := hep (show y ∈ ({x,y} : Finset ℕ) by simp)
    have ha := het (show x ∈ ({x,y} : Finset ℕ) by simp)
    have hb := het (show y ∈ ({x,y} : Finset ℕ) by simp)
    have hbad : ¬g ∣ d := fun h => hoff (fun w hw =>
      ((hline z hz x ha).residue.of_dvd h).trans (hl x hx w hw).residue)
    obtain ⟨h₁,h₂⟩ := off_chord hl ht hd hline hbad hxy hx hy ha hb
    exact ⟨x,y,rfl,hy,by simp [sup_eq_right.mpr hxy.le],by omega⟩
  apply card_le_card_of_injOn (fun e : Finset ℕ => e.sup id)
  · intro e he
    obtain ⟨_,_,_,hy,heq,_⟩ := pair e he
    exact heq.symm ▸ hy
  · intro e he f hf heq
    obtain ⟨x,y,h₁,_,h₂,h₃⟩ := pair e he
    obtain ⟨u,v,h₄,_,h₅,h₆⟩ := pair f hf
    change e.sup id = f.sup id at heq
    rw [h₁,h₄,show x = u by omega,show y = v by omega]

private theorem grid_loss (hl : Line P g) (hg : 0 < g) (hzp : z ∉ P)
    (hgrid : ∀ x ∈ P, z ≡ x [MOD g]) (hfar : ¬NearSite P z g) :
    (lostPairs P z).card ≤ addUp (Loss.mask true (Loss.pairs P.card)) (max 160 P.card) := by
  let R := (Icc 1 P.card).filter (Loss.keep true)
  let C := fun p => P.filter (fun x => z ≡ x [MOD g*p])
  have bound (p) (hp : 0 < p) : (C p).card ≤ (P.card+p-1)/p := by
    refine spacing hl hg hp (filter_subset _ _) ?_
    intro x hx y hy
    exact (Nat.ModEq.symm (mem_filter.mp hx).2).trans (mem_filter.mp hy).2
  let B := fun p => (C p).powersetCard 2
  have sub : lostPairs P z ⊆ R.biUnion B := by
    intro e he
    obtain ⟨hep,hc,T,ht,d,hd,hline,hz,het⟩ := lost_line hzp he
    obtain ⟨x,y,hxy,rfl⟩ := sorted_pair hc
    have hx := hep (show x ∈ ({x,y} : Finset ℕ) by simp)
    have hy := hep (show y ∈ ({x,y} : Finset ℕ) by simp)
    have ha := het (show x ∈ ({x,y} : Finset ℕ) by simp)
    have hb := het (show y ∈ ({x,y} : Finset ℕ) by simp)
    have hdiv : g ∣ d := by
      by_contra hn
      have h₁ := (off_chord hl ht hd hline hn hxy hx hy ha hb).1
      have hh := (Nat.modEq_iff_dvd' (show x ≤ z by omega)).mp (hgrid x hx).symm
      rw [show z-x=d by omega] at hh
      exact hn hh
    obtain ⟨p,hp,hpd⟩ := far_step hfar ht hd hline hz hzp hx ha hdiv
    have hp₀ : 0 < p := Nat.pos_of_dvd_of_pos ((dvd_mul_left p g).trans hpd) hd
    have he' : ({x,y} : Finset ℕ) ⊆ C p :=
      fun w hw => mem_filter.mpr ⟨hep hw,(hline z hz w (het hw)).residue.of_dvd hpd⟩
    have he'' := (Nat.le_div_iff_mul_le hp₀).mp ((card_le_card he').trans (bound p hp₀))
    rw [hc] at he''
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp₀,by omega⟩,hp⟩,
      mem_powersetCard.mpr ⟨he',hc⟩⟩
  have hsub : R ⊆ Icc 1 (max 160 P.card) :=
    fun _ h => mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp h).1).1,
      (mem_Icc.mp (mem_filter.mp h).1).2.trans (le_max_right _ _)⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans
    (le_trans ?_ (loss_le_mask hsub (fun _ h => (mem_filter.mp h).2))))
  apply sum_le_sum
  intro p hp
  unfold B
  rw [card_powersetCard]
  exact Nat.choose_le_choose 2 (bound p (mem_Icc.mp (mem_filter.mp hp).1).1)

theorem far_price (hl : Line P g) (hg : 0 < g) (hzp : z ∉ P)
    (hk : 38 ≤ P.card) (hfar : ¬NearSite P z g) :
    2*(P.card+1)^2 ≤ 5*(intrinsic (insert z P)).card := by
  have hinj : (chargedPairs (insert z P) P z).card ≤ (intrinsic (insert z P)).card := by
    apply card_le_card_of_injOn (fun e => insert z e)
    · exact fun _ h => (mem_filter.mp h).2
    · intro e he f hf hh
      have h (e) (he : e ∈ chargedPairs (insert z P) P z) : z ∉ e :=
        fun hz => hzp ((mem_powersetCard.mp (mem_filter.mp he).1).1 hz)
      have := congrArg (fun t : Finset ℕ => t.erase z) hh
      simpa [h e he,h f hf] using this
  have he : (lostPairs P z).card + (chargedPairs (insert z P) P z).card =
      P.card*(P.card-1)/2 := by
    rw [← Nat.choose_two_right,← card_powersetCard]
    exact card_sdiff_add_card_eq_card (filter_subset _ _)
  have heven : 2 ∣ P.card*(P.card-1) := by
    rcases (show 2 ∣ P.card ∨ 2 ∣ P.card-1 by omega) with h|h
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right h _
  by_cases hr : ∀ x ∈ P, z ≡ x [MOD g]
  · have hb := grid_loss hl hg hzp hr hfar
    have hu := Loss.universal true P.card hk
    simp only [↓reduceIte] at hu
    omega
  have hb := off_loss hl hzp hr
  have hu : 4*(P.card+1)^2 + 10*P.card ≤ 5*(P.card*(P.card-1)) := by
    nlinarith only [hk,Nat.mul_le_mul_right P.card hk,show P.card-1+1=P.card by omega]
  omega

#print axioms far_price
end Erdos272.Nonstarred.Cutoff820.AllOrders
