import Nonstarred.Cutoff820.AllOrders.SieveLines
namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical
variable {A P T : Finset ℕ} {z g D d : ℕ}

private theorem no_join (hs : Scale P z g 1) (ha : P ⊆ A) (hz : z ∈ A \ P)
    (hl : longest A ≤ P.card) {x : ℕ} (hx : x ∈ P) (h : x ∈ component A z g) : False := by
  have line : Line P g := by simpa using hs.line
  have sub : P ⊆ component A z g := by
    intro y hy
    have a : Track A z z g g x := (mem_filter.mp h).2
    have b := line x hx y hy
    refine mem_filter.mpr ⟨ha hy,dvd_refl _,hs.res y hy,?_⟩
    intro w hw hv hr
    by_cases h' : min z x ≤ w ∧ w ≤ max z x
    · exact a.fill w h'.1 h'.2 hr
    · exact ha (b.fill w (by omega) (by omega) (a.residue.symm.trans hr))
  have hle := (component_cap (mem_sdiff.mp hz).1 hs.pos).trans hl
  exact (mem_sdiff.mp hz).2 ((eq_of_subset_of_card_le sub hle).symm ▸
    component_root (mem_sdiff.mp hz).1 g)

private theorem covered_class (hs : Scale P z g D) (ha : P ⊆ A) (hz : z ∈ A \ P)
    (hl : longest A ≤ P.card) (ht : T ⊆ A) (hap : NonemptyAP T) (hzt : z ∈ T)
    {e : Finset ℕ} (he : e ∈ P.powersetCard 2) (het : e ⊆ T) :
    ∃ p, Nat.Prime p ∧ e ⊆ sieveClass A P z g D p := by
  obtain ⟨d,hd,hline⟩ := line_of_ap hap
  obtain ⟨hep,hcard⟩ := mem_powersetCard.mp he
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < e.card by omega)
  by_cases h : d ∣ g
  · have hec : e ⊆ component A z g := by
      intro y hy
      have hr := hline z hzt y (het hy)
      exact mem_filter.mpr ⟨ht (het hy),dvd_refl _,hs.res y (hep hy),
        fun t a b r => ht (hr.fill t a b (r.of_dvd h))⟩
    have hn : D ≠ 1 := by
      rintro rfl
      exact no_join hs ha hz hl (hep hx) (hec hx)
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hn
    exact ⟨p,hp,by rw [sieveClass,if_pos hpd]; exact subset_inter hep hec⟩
  · obtain ⟨r,hr⟩ := Nat.dvd_lcm_right d g
    have hn : r ≠ 1 := by
      intro he'
      have hd' := Nat.dvd_lcm_left d g
      rw [hr,he',mul_one] at hd'
      exact h hd'
    obtain ⟨p,hp,hpr⟩ := Nat.exists_prime_and_dvd hn
    have hres (y) (hy : y ∈ e) : z ≡ y [MOD g*p] := by
      have a := combine_residue (hline z hzt y (het hy)).residue (hs.res y (hep hy))
      exact a.of_dvd (by rw [hr]; exact Nat.mul_dvd_mul_left g hpr)
    have hpd : ¬p ∣ D := fun h' => hs.maximal p hp h' x (hep hx) (hres x hx)
    refine ⟨p,hp,?_⟩
    rw [sieveClass,if_neg hpd]
    exact fun y hy => mem_filter.mpr ⟨hep hy,hres y hy⟩

def sievePrimes (k : ℕ) := (range k).filter Nat.Prime
def sieveLoss (k : ℕ) := ∑ p ∈ sievePrimes k, ((k+p-1)/p).choose 2
def sieveUnit (k : ℕ) := k.choose 2 - sieveLoss k

noncomputable def chargedPairs (A P : Finset ℕ) (z : ℕ) :=
  (P.powersetCard 2).filter (fun e => insert z e ∈ intrinsic A)

theorem sieve_one (hp : NonemptyAP P) (ha : P ⊆ A) (hz : z ∈ A \ P)
    (hl : longest A ≤ P.card) :
    sieveUnit P.card ≤ (chargedPairs A P z).card := by
  obtain ⟨g,D,hs⟩ := choose_scale hp z
  let B := fun p => (sieveClass A P z g D p).powersetCard 2
  have sub : P.powersetCard 2 \ chargedPairs A P z ⊆ (sievePrimes P.card).biUnion B := by
    intro e he
    obtain ⟨he,hn⟩ := mem_sdiff.mp he
    obtain ⟨hep,hc⟩ := mem_powersetCard.mp he
    have hne : z ∉ e := fun h => (mem_sdiff.mp hz).2 (hep h)
    have hnot : ¬ ∀ T ⊆ A, NonemptyAP T → ¬ insert z e ⊆ T := by
      intro h
      apply hn
      exact mem_filter.mpr ⟨he,mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨insert_subset (mem_sdiff.mp hz).1 (hep.trans ha),by rw [card_insert_of_not_mem hne,hc]⟩,h⟩⟩
    push_neg at hnot
    obtain ⟨T,ht,hap,hsub⟩ := hnot
    obtain ⟨hzt,het⟩ := insert_subset_iff.mp hsub
    obtain ⟨p,hp',he'⟩ := covered_class hs ha hz hl ht hap hzt he het
    have hle := (card_le_card he').trans (class_bound hs (mem_sdiff.mp hz).1 hl hp')
    have hlt : p < P.card := by
      have hh := (Nat.le_div_iff_mul_le hp'.pos).mp hle
      rw [hc] at hh
      have := hp'.pos
      omega
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_range.mpr hlt,hp'⟩,
      mem_powersetCard.mpr ⟨he',hc⟩⟩
  have hb : ((sievePrimes P.card).biUnion B).card ≤ sieveLoss P.card := by
    refine card_biUnion_le.trans (sum_le_sum ?_)
    intro p h
    unfold B
    rw [card_powersetCard]
    exact Nat.choose_le_choose 2 (class_bound hs (mem_sdiff.mp hz).1 hl (mem_filter.mp h).2)
  have h := (card_le_card sub).trans hb
  have e := card_sdiff_add_card_eq_card
    (show chargedPairs A P z ⊆ P.powersetCard 2 from filter_subset _ _)
  rw [card_powersetCard] at e
  unfold sieveUnit
  omega

#print axioms sieve_one

theorem sieve_price_core (hp : NonemptyAP P) (ha : P ⊆ A) (hl : longest A ≤ P.card) :
    (A.card-P.card)*sieveUnit P.card ≤ (intrinsic A).card := by
  have bound : ((A \ P).sigma (chargedPairs A P)).card ≤ (intrinsic A).card := by
    apply card_le_card_of_injOn (fun p : Σ _ : ℕ, Finset ℕ => insert p.1 p.2)
    · rintro ⟨z,e⟩ h
      exact (mem_filter.mp (mem_sigma.mp h).2).2
    · rintro ⟨z,e⟩ h ⟨w,f⟩ h' he
      change insert z e = insert w f at he
      obtain ⟨hz,het⟩ := mem_sigma.mp h
      obtain ⟨hw,hft⟩ := mem_sigma.mp h'
      have h₁ : e ⊆ P := (mem_powersetCard.mp (mem_filter.mp het).1).1
      have h₂ : f ⊆ P := (mem_powersetCard.mp (mem_filter.mp hft).1).1
      have hz' : z ∉ P := (mem_sdiff.mp hz).2
      have hw' : w ∉ P := (mem_sdiff.mp hw).2
      have eq := (mem_insert.mp (show z ∈ insert w f by rw [← he]; simp)).resolve_right
        (fun h => hz' (h₂ h))
      subst w
      have hh := congrArg (fun t : Finset ℕ => t.erase z) he
      simp only [erase_insert (show z ∉ e from fun h => hz' (h₁ h)),
        erase_insert (show z ∉ f from fun h => hw' (h₂ h))] at hh
      subst f
      rfl
  rw [card_sigma] at bound
  have h := sum_le_sum (s := A \ P) (fun z hz => sieve_one hp ha hz hl)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_sdiff ha] at h
  exact h.trans bound

theorem sieve_price (A : Finset ℕ) :
    (A.card-longest A)*sieveUnit (longest A) ≤ (intrinsic A).card := by
  by_cases h : (A.powerset.filter NonemptyAP).Nonempty
  · obtain ⟨P,hp,hl⟩ := exists_mem_eq_sup _ h Finset.card
    change longest A = P.card at hl
    rw [hl]
    exact sieve_price_core (mem_filter.mp hp).2 (mem_powerset.mp (mem_filter.mp hp).1) hl.le
  · have he := not_nonempty_iff_eq_empty.mp h
    simp [longest,he,sieveUnit]

#print axioms sieve_price
end Erdos272.Nonstarred.Cutoff820.AllOrders
