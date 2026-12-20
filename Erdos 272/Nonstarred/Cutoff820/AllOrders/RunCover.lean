import Nonstarred.Cutoff820.AllOrders.RunIndex

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset Run
open scoped Classical

def startsAt (u b : ℕ) := range (u-b) ×ˢ ((range b).filter (Nat.Coprime b))
def patterns (u : ℕ) := (Ico 2 u).sigma (startsAt u)
def runValue (u : ℕ) := ∑ b ∈ Ico 2 u, (u-b)*b.totient

theorem patterns_card (u : ℕ) : (patterns u).card = runValue u := by
  simp only [patterns,card_sigma,startsAt,card_product,card_range,runValue,Nat.totient]

theorem ordered_three {t : Finset ℕ} (h : t.card = 3) :
    ∃ x y z, x < y ∧ y < z ∧ t = {x,y,z} := by
  have hn := card_pos.mp (show 0 < t.card by omega)
  let x := t.min' hn
  let z := t.max' hn
  have hx : x ∈ t := min'_mem _ _
  have hz : z ∈ t := max'_mem _ _
  have hne : (t \ {x,z}).Nonempty := by
    apply card_pos.mp
    have hle := le_card_sdiff ({x,z} : Finset ℕ) t
    have := card_le_two (a := x) (b := z)
    omega
  obtain ⟨y,hy⟩ := hne
  obtain ⟨hy,he⟩ := mem_sdiff.mp hy
  simp only [mem_insert,mem_singleton] at he
  have h₁ : x < y := lt_of_le_of_ne (min'_le t y hy) (fun e => he (Or.inl e.symm))
  have h₂ : y < z := lt_of_le_of_ne (le_max' t y hy) (fun e => he (Or.inr e))
  refine ⟨x,y,z,h₁,h₂,Eq.symm (eq_of_subset_of_card_le
    (insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))) ?_)⟩
  rw [card_insert_of_not_mem (by simp [h₁.ne,(h₁.trans h₂).ne]),card_pair h₂.ne,h]

abbrev Pattern := Σ _ : ℕ, ℕ × ℕ
noncomputable def decode (r : Run) (p : Pattern) : Finset ℕ :=
  {atSite r p.2.1,atSite r (p.2.1+p.2.2),atSite r (p.2.1+p.1)}

variable {A : Finset ℕ} {x y z : ℕ}

theorem good_code (hxy : x < y) (hyz : y < z)
    (hsub : ({x,y,z} : Finset ℕ) ⊆ A) (hh : tripleHull x y z ⊆ A) :
    ∃ r ∈ runs A, ∃ p ∈ patterns (len r), decode r p = {x,y,z} := by
  let d := Nat.gcd (y-x) (z-x)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
  have ha : d ∣ y-x := Nat.gcd_dvd_left _ _
  have hb : d ∣ z-x := Nat.gcd_dvd_right _ _
  have hx : x ∈ A := hsub (by simp)
  have hz : z ∈ A := hsub (by simp)
  let P := component A x d
  have sub : ({x,y,z} : Finset ℕ) ⊆ P := by
    intro w hw
    have hm : x ≤ w ∧ w ≤ z ∧ d ∣ w-x := by
      simp only [mem_insert,mem_singleton] at hw
      rcases hw with rfl|rfl|rfl
      · exact ⟨le_rfl,by omega,by simp⟩
      · exact ⟨hxy.le,hyz.le,ha⟩
      · exact ⟨by omega,le_rfl,hb⟩
    refine mem_filter.mpr ⟨hsub hw,dvd_refl _,(Nat.modEq_iff_dvd' hm.1).mpr hm.2.2,?_⟩
    intro s hs hu he
    have h₁ : x ≤ s := by omega
    exact hh (mem_filter.mpr ⟨mem_Icc.mpr ⟨h₁,by omega⟩,(Nat.modEq_iff_dvd' h₁).mp he⟩)
  let r : Run := (d,P)
  have hr : r ∈ runs A := by
    have hsup : z ≤ A.sup id := le_sup (f := id) hz
    have := Nat.le_of_dvd (show 0 < z-x by omega) hb
    have hc := card_le_card sub
    rw [card_insert_of_not_mem (by simp [hxy.ne,(hxy.trans hyz).ne]),card_pair hyz.ne] at hc
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hd,by change d ≤ _; omega⟩,
      mem_powerset.mpr (filter_subset _ _)⟩,hc,x,hx,rfl⟩
  obtain ⟨i,hi,he⟩ := (site_rep hr x).mp (sub (by simp))
  obtain ⟨j,hj,he'⟩ := (site_rep hr z).mp (sub (by simp))
  let a := (y-x)/d
  let b := (z-x)/d
  have h₁ : a*d = y-x := Nat.div_mul_cancel ha
  have h₂ : b*d = z-x := Nat.div_mul_cancel hb
  have hpos : 0 < a := Nat.pos_of_ne_zero (fun h => by rw [h,zero_mul] at h₁; omega)
  have hab : a < b := (Nat.mul_lt_mul_right hd).mp (by omega)
  have hcop : b.Coprime a := (Nat.coprime_div_gcd_div_gcd hd).symm
  have hstep (m : ℕ) : atSite r (i+m) = x+m*d := by
    rw [he]
    unfold atSite
    change start r + (i+m)*d = start r + i*d + m*d
    ring
  have heq : i+b = j := by
    have h : atSite r (i+b) = atSite r j := by rw [hstep,← he']; omega
    exact (Nat.mul_left_inj (data hr).1.ne').mp (Nat.add_left_cancel h)
  refine ⟨r,hr,⟨b,i,a⟩,mem_sigma.mpr ⟨mem_Ico.mpr ⟨?_,?_⟩,mem_product.mpr
    ⟨mem_range.mpr ?_,mem_filter.mpr ⟨mem_range.mpr hab,hcop⟩⟩⟩,?_⟩
  · change 2 ≤ b; omega
  · change b < len r; omega
  · change i < len r-b; omega
  · change ({atSite r i,atSite r (i+a),atSite r (i+b)} : Finset ℕ) = _
    rw [hstep,hstep,← he,show x+a*d = y by omega,show x+b*d = z by omega]

theorem run_cover (A : Finset ℕ) :
    A.card.choose 3 ≤ (intrinsic A).card + ∑ r ∈ runs A, runValue (len r) := by
  let C := (runs A).sigma (fun r => patterns (len r))
  let f := fun p : Σ _ : Run, Pattern => decode p.1 p.2
  have sub : A.powersetCard 3 \ intrinsic A ⊆ C.image f := by
    intro t ht
    obtain ⟨ht,hn⟩ := mem_sdiff.mp ht
    have hh : ¬∀ P ⊆ A, NonemptyAP P → ¬t ⊆ P := fun h => hn (mem_filter.mpr ⟨ht,h⟩)
    push_neg at hh
    obtain ⟨P,hp,hap,hs⟩ := hh
    obtain ⟨x,y,z,hxy,hyz,rfl⟩ := ordered_three (mem_powersetCard.mp ht).2
    have hu := tripleHull_subset_of_AP (x := x) (y := y) (z := z) hap
      (hs (by simp)) (hs (by simp)) (hs (by simp))
    obtain ⟨r,hr,p,hp',he⟩ := good_code hxy hyz (hs.trans hp) (hu.trans hp)
    exact mem_image.mpr ⟨⟨r,p⟩,mem_sigma.mpr ⟨hr,hp'⟩,he⟩
  have h := (card_le_card sub).trans card_image_le
  have e := card_sdiff_add_card_eq_card (show intrinsic A ⊆ A.powersetCard 3 from filter_subset _ _)
  rw [card_powersetCard] at e
  simp only [C,card_sigma,patterns_card] at h
  omega

#print axioms run_cover
end Erdos272.Nonstarred.Cutoff820.AllOrders
