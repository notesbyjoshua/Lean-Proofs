import Nonstarred.OneSidedAllocationLean.OutsidePriority
import Nonstarred.RefinedTailLean.EndpointCount

namespace Erdos272.Nonstarred

open Finset

private theorem shorter_cross_pair_preferred {n c L R i p b a : ℕ}
    (hci : c < i) (hiL : i ≤ L) (hLR : L ≤ R) (hp : R < p)
    (hib : i ≤ b) (hbR : b ≤ R) (hRa : R < a) (hap : a ≤ p)
    (hgap : a-b < p-i) (hpn : p ≤ n) :
    oneSidedPriority n L R b a < oneSidedPriority n L R i p := by
  unfold oneSidedPriority
  simp only [show ¬ L < i by omega,show ¬ p ≤ R by omega,hiL,and_false,or_false,
    if_false,if_true,one_mul,show ¬ a ≤ R by omega]
  by_cases h : L < b
  · simp [hbR,h]
    omega
  · simp [show b ≤ L by omega, h]
    omega

private theorem predecessor_step {P : Finset ℕ} {s d k b a : ℕ}
    (hd : 0 < d) (hr : ∀ x, x ∈ P ↔ ∃ j < k, x = s+j*d)
    (hb : b ∈ P) (ha : a ∈ P) (hba : b < a)
    (hgap : ∀ t ∈ P, b < t → t < a → False) : a-b = d := by
  obtain ⟨i,hi,hib⟩ := (hr b).mp hb
  obtain ⟨j,hj,hja⟩ := (hr a).mp ha
  have hlt : i < j := Nat.lt_of_mul_lt_mul_right (show i*d < j*d by omega)
  have hnext : j = i+1 := by
    by_contra hn
    have hj' : i+1 < j := by omega
    have hpoint : s+(i+1)*d ∈ P := (hr _).mpr ⟨i+1,hj'.trans hj,rfl⟩
    have h₁ := Nat.mul_lt_mul_of_pos_right (show i < i+1 by omega) hd
    have h₂ := Nat.mul_lt_mul_of_pos_right hj' hd
    exact hgap _ hpoint (by omega) (by omega)
  rw [hnext,Nat.add_mul] at hja
  omega

theorem selected_qx_restriction_no_long_ap {n c L R i p : ℕ} {A : Finset ℕ}
    (hci : c < i) (hiL : i ≤ L) (hLR : L ≤ R) (hp : R < p) (hpn : p ≤ n)
    (hdef : RootPairDefect A c i p)
    (hmin : ∀ q ∈ oneSidedEligible A c L R,
      oneSidedPriority n L R i p ≤ oneSidedPriority n L R q.1 q.2)
    (hdel : ∀ u v, RootPairDefect A c u v →
      u ≠ L ∧ v ≠ L ∧ u ≠ R ∧ v ≠ R)
    (hcard : 3 ≤ (A ∩ Icc i p).card) :
    ¬ NonemptyAP (A ∩ Icc i p) := by
  classical
  let P := A ∩ Icc i p
  intro hAP
  have hiA : i ∈ A := root_pair_defect_subset hdef (by simp)
  have hpA : p ∈ A := root_pair_defect_subset hdef (by simp)
  have hcA : c ∈ A := root_pair_defect_subset hdef (by simp)
  have hip : i < p := hdef.1
  have hiP : i ∈ P := mem_inter.mpr ⟨hiA,mem_Icc.mpr ⟨le_rfl,hip.le⟩⟩
  have hpP : p ∈ P := mem_inter.mpr ⟨hpA,mem_Icc.mpr ⟨hip.le,le_rfl⟩⟩
  let U := P.filter (· ≤ R)
  let V := P.filter (R < ·)
  have hU : U.Nonempty := ⟨i,mem_filter.mpr ⟨hiP,by omega⟩⟩
  have hV : V.Nonempty := ⟨p,mem_filter.mpr ⟨hpP,hp⟩⟩
  let b := U.max' hU
  let a := V.min' hV
  obtain ⟨hbP,hbR⟩ := mem_filter.mp (show b ∈ U from max'_mem _ _)
  obtain ⟨haP,hRa⟩ := mem_filter.mp (show a ∈ V from min'_mem _ _)
  have hbA := (mem_inter.mp hbP).1
  have hbi := (mem_Icc.mp (mem_inter.mp hbP).2).1
  have haA := (mem_inter.mp haP).1
  have hap' := (mem_Icc.mp (mem_inter.mp haP).2).2
  have hba : b < a := hbR.trans_lt hRa
  have hgap : ∀ t ∈ A, b < t → t < a → False := by
    intro t ht hbt hta
    have htP : t ∈ P := mem_inter.mpr ⟨ht,mem_Icc.mpr ⟨by omega,by omega⟩⟩
    by_cases htR : t ≤ R
    · exact (not_lt_of_ge (le_max' U _ (mem_filter.mpr ⟨htP,htR⟩))) hbt
    · exact (not_lt_of_ge (min'_le V _ (mem_filter.mpr ⟨htP,by omega⟩))) hta
  have hshort : a-b < p-i := by
    by_contra! h
    have he₁ : a = p := by omega
    have he₂ : b = i := by omega
    have hsub : P ⊆ ({i,p} : Finset ℕ) := by
      intro t ht
      obtain ⟨htA,htI⟩ := mem_inter.mp ht
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp htI
      simp only [mem_insert,mem_singleton]
      by_contra! hne
      exact hgap t htA (by omega) (by omega)
    have hC := card_le_card hsub
    rw [card_pair hip.ne] at hC
    exact (by have : 3 ≤ P.card := hcard; omega)
  have hnot := preferred_pair_not_defective hmin hdel (by omega)
    (shorter_cross_pair_preferred hci hiL hLR hp hbi hbR hRa hap' hshort hpn)
  have hcb : c < b := by omega
  have hcut : tripleHull c b a ⊆ A := by
    by_contra hn
    exact hnot ⟨hba,c,b,a,⟨hcb,hba,hcA,hbA,haA,hn⟩,rfl⟩
  have hg := left_gap_hull_step hba hcb hgap hcut
  obtain ⟨s,d,k,hd,hk,hr⟩ := hAP
  have hd' : a-b = d := predecessor_step hd hr hbP haP hba (fun t ht => hgap t (mem_inter.mp ht).1)
  rw [hd'] at hg
  have hdc : d ∣ b-c := hg ▸ Nat.gcd_dvd_left _ _
  have hda : d ∣ a-c := hg ▸ Nat.gcd_dvd_right _ _
  have hs : s = i := by
    have hsP : s ∈ P := (hr _).mpr ⟨0,hk,by simp⟩
    have h₁ := (mem_Icc.mp (mem_inter.mp hsP).2).1
    obtain ⟨j,_,hj⟩ := (hr i).mp hiP
    omega
  rw [hs] at hr
  have hdP (x : ℕ) (hx : x ∈ P) : d ∣ x-i := by
    obtain ⟨j,_,he⟩ := (hr x).mp hx
    rw [he,Nat.add_sub_cancel_left]
    exact dvd_mul_left _ _
  have hdi : d ∣ i-c := by
    have he : (b-c)-(b-i) = i-c := by omega
    exact he ▸ Nat.dvd_sub hdc (hdP b hbP)
  have hdp : d ∣ p-c := by
    have he : (i-c)+(p-i) = p-c := by omega
    exact he ▸ Nat.dvd_add hdi (hdP p hpP)
  have hHull : tripleHull c i p ⊆ A := by
    intro t ht
    obtain ⟨htI,htd⟩ := mem_filter.mp ht
    obtain ⟨hct,htp⟩ := mem_Icc.mp htI
    have ht' := (Nat.dvd_gcd hdi hdp).trans htd
    by_cases htA : t ≤ a
    · exact hcut (mem_filter.mpr ⟨mem_Icc.mpr ⟨hct,htA⟩,hg.symm ▸ ht'⟩)
    · have he : (t-c)-(i-c) = t-i := by omega
      obtain ⟨j,hj⟩ := he ▸ Nat.dvd_sub ht' hdi
      obtain ⟨l,hl,hlp⟩ := (hr _).mp hpP
      rw [Nat.mul_comm d j] at hj
      have hjd : j*d ≤ l*d := by omega
      have hji := Nat.le_of_mul_le_mul_right hjd hd
      exact (mem_inter.mp ((hr t).mpr ⟨j,hji.trans_lt hl,by omega⟩)).1
  obtain ⟨_,u,v,w,hD,hT⟩ := hdef
  have hs' : u = c ∧ v = i ∧ w = p := by
    have hlu : u ∈ ({c,i,p} : Finset ℕ) := hT.symm ▸ (by simp : u ∈ ({u,v,w} : Finset ℕ))
    have hlv : v ∈ ({c,i,p} : Finset ℕ) := hT.symm ▸ (by simp : v ∈ ({u,v,w} : Finset ℕ))
    have hlw : w ∈ ({c,i,p} : Finset ℕ) := hT.symm ▸ (by simp : w ∈ ({u,v,w} : Finset ℕ))
    simp only [mem_insert,mem_singleton] at hlu hlv hlw
    have := hD.1
    have := hD.2.1
    omega
  obtain ⟨rfl,rfl,rfl⟩ := hs'
  exact hD.2.2.2.2.2 hHull

#print axioms selected_qx_restriction_no_long_ap

end Erdos272.Nonstarred
