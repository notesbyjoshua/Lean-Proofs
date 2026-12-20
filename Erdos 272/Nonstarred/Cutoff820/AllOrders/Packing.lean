import Nonstarred.Cutoff820.AllOrders.Layers
import Nonstarred.Cutoff820.AllOrders.Tracks

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset

private def primitiveRunSites (u m d : ℕ) : Finset ℕ :=
  ((range (m/d)).filter (Nat.Coprime (m/d))).image (fun i => u+i*d)

private theorem primitiveRunSites_card {u m d : ℕ} (hd : 0 < d) :
    (primitiveRunSites u m d).card = (m/d).totient := by
  rw [primitiveRunSites,card_image_of_injective, Nat.totient_eq_card_coprime]
  intro i j h
  exact (Nat.mul_left_inj hd.ne').mp (Nat.add_left_cancel h)

private theorem primitiveRunSites_spec {u m d z : ℕ} (hd : 0 < d) (hdm : d ∣ m)
    (hb : 1 < m/d) (hz : z ∈ primitiveRunSites u m d) :
    u < z ∧ z < u+m ∧ d ∣ z-u ∧ m.gcd (z-u) = d := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  obtain ⟨hi,hcop⟩ := mem_filter.mp hi
  have hi' := mem_range.mp hi
  have hi0 : i ≠ 0 := by
    intro he
    subst i
    have h := hcop.gcd_eq_one
    rw [Nat.gcd_zero_right] at h
    omega
  have hm : (m/d)*d = m := Nat.div_mul_cancel hdm
  have hlt := Nat.mul_lt_mul_of_pos_right hi' hd
  have hp := Nat.mul_pos (Nat.pos_of_ne_zero hi0) hd
  refine ⟨by omega,by omega,?_,?_⟩
  · rw [Nat.add_sub_cancel_left]
    exact dvd_mul_left _ _
  · rw [Nat.add_sub_cancel_left,← hm,Nat.gcd_mul_right,hcop.gcd_eq_one,one_mul]

variable {U P : Finset ℕ} {u v m d : ℕ}

noncomputable def layers (U : Finset ℕ) (u v m : ℕ) : Finset ℕ := by
  classical
  exact m.divisors.filter fun d => 1 < m/d ∧ positiveRun U u v d

theorem mem_layers (h : Base P u v m) :
    d ∈ layers U u v m ↔ d ∣ m ∧ 1 < m/d ∧ positiveRun U u v d := by
  classical
  simp [layers,Nat.mem_divisors,h.pos.ne']

abbrev Key := Σ _ : ℕ, Σ _ : ℕ, ℕ

noncomputable def inside (U : Finset ℕ) (u v m : ℕ) : Finset Key :=
  (layers U u v m).sigma (fun d => labels (m/d))

def outside (U : Finset ℕ) (u v : ℕ) := U \ Icc u v

/-- Full capacity of the internal layers before choosing any labels. -/
theorem layer_capacity (h : Base P u v m) :
    ∑ d ∈ layers U u v m, (m/d).totient ≤ ((U ∩ Icc u v) \ P).card := by
  have he : ((layers U u v m).sigma (primitiveRunSites u m)).card =
      ∑ d ∈ layers U u v m, (m/d).totient := by
    rw [card_sigma]
    refine sum_congr rfl (fun d hd => ?_)
    exact primitiveRunSites_card (Nat.pos_of_dvd_of_pos ((mem_layers h).mp hd).1 h.pos)
  rw [← he]
  apply card_le_card_of_injOn (fun p : Σ _ : ℕ, ℕ => p.2)
  · rintro ⟨i,z⟩ hp
    obtain ⟨hi,hz⟩ := mem_sigma.mp hp
    obtain ⟨hd,hb,hr⟩ := (mem_layers h).mp hi
    obtain ⟨hl,hu,hdiv,hg⟩ := primitiveRunSites_spec (Nat.pos_of_dvd_of_pos hd h.pos) hd hb hz
    change z < u+m at hu
    have hh := h.len
    have hz' : z ∈ Icc u v := mem_Icc.mpr ⟨hl.le,by omega⟩
    refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨hr z hz' hdiv,hz'⟩,?_⟩
    intro he
    have hm := (Nat.modEq_iff_dvd' hl.le).mp ((h.mem z).mp he).2.2
    rw [Nat.gcd_eq_left_iff_dvd.mpr hm] at hg
    change m = i at hg
    change 1 < m/i at hb
    rw [← hg,Nat.div_self h.pos] at hb
    omega
  · rintro ⟨i,z⟩ hi ⟨j,w⟩ hj he
    change z = w at he
    subst w
    obtain ⟨hi,hz⟩ := mem_sigma.mp hi
    obtain ⟨hj,hw⟩ := mem_sigma.mp hj
    obtain ⟨hd,hb,_⟩ := (mem_layers h).mp hi
    obtain ⟨hd',hb',_⟩ := (mem_layers h).mp hj
    have hg := (primitiveRunSites_spec (Nat.pos_of_dvd_of_pos hd h.pos) hd hb hz).2.2.2
    have hg' := (primitiveRunSites_spec (Nat.pos_of_dvd_of_pos hd' h.pos) hd' hb' hw).2.2.2
    have hij : i = j := hg.symm.trans hg'
    rw [hij]

theorem inside_budget (h : Base P u v m) :
    (inside U u v m).card ≤ ((U ∩ Icc u v) \ P).card := by
  rw [inside,card_sigma]
  exact (sum_le_sum (fun _ hi => labels_cap ((mem_layers h).mp hi).2.1)).trans (layer_capacity h)

#print axioms layer_capacity

noncomputable def supply (U : Finset ℕ) (u v m : ℕ) :=
  (outside U u v).disjSum (inside U u v m)

theorem supply_budget (h : Base P u v m) :
    (supply U u v m).card ≤ (U \ P).card := by
  rw [supply,card_disjSum]
  have h1 : Disjoint (outside U u v) ((U ∩ Icc u v) \ P) := by
    exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (mem_inter.mp (mem_sdiff.mp hy).1).2
  refine (Nat.add_le_add_left (inside_budget (U := U) h) _).trans ?_
  rw [← card_union_of_disjoint h1]
  apply card_le_card
  intro x hx
  rcases mem_union.mp hx with ho|hi
  · obtain ⟨hu,hx⟩ := mem_sdiff.mp ho
    exact mem_sdiff.mpr ⟨hu,fun hp => hx (mem_Icc.mpr
      ⟨((h.mem x).mp hp).1,((h.mem x).mp hp).2.1⟩)⟩
  · exact mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hi).1).1,(mem_sdiff.mp hi).2⟩

#print axioms supply_budget
end Erdos272.Nonstarred.Cutoff820.AllOrders
