import Nonstarred.Cutoff820.AllOrders.BlockCount
namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset

structure NearLabel (A P : Finset ℕ) (a b d z v : ℕ) : Prop where
  core : CoreAt A P d 1
  base : Base P a b d
  wide : a+37*d ≤ b
  extra : z ∈ A \ P
  close : z ≤ b+5*d ∧ a ≤ z+5*d
  left : a ≤ v+5*d
  right : v ≤ b+5*d
  lattice : ∀ x ∈ A, a ≡ x [MOD d]

variable {A B P Q : Finset ℕ} {a b c e d z w v : ℕ}

theorem NearLabel.overlap (h : NearLabel A P a b d z v) (k : NearLabel B Q c e d w v)
    (hg : (a+7*d ≤ v ↔ c+7*d ≤ v)) : a+2*d ≤ e := by
  have := h.left
  have := k.right
  have := k.wide
  by_cases h₀ : a+7*d ≤ v
  · omega
  · have := mt hg.mpr h₀
    omega

private theorem base_block (h : Base P a b d) {x : ℕ} (hl : a ≤ x)
    (hu : x+2*d ≤ b) (hr : a ≡ x [MOD d]) : block x d 3 ⊆ P := by
  intro y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  have := Nat.mul_le_mul_right d (show i ≤ 2 from Nat.le_of_lt_succ (mem_range.mp hi))
  exact (h.mem _).mpr ⟨by omega,by omega,hr.trans (by simp [Nat.ModEq])⟩

theorem NearLabel.shared (h : NearLabel A P a b d z v) (k : NearLabel B Q c e d w v)
    (hg : (a+7*d ≤ v ↔ c+7*d ≤ v)) (hr : a ≡ c [MOD d]) : SharedBlock P Q d 1 := by
  have := h.wide
  have := k.wide
  rcases le_total a c with hle|hle
  · exact block_shared h.core.pos (base_block h.base hle (k.overlap h hg.symm) hr)
      (base_block k.base le_rfl (by omega) (Nat.ModEq.refl _))
  · exact block_shared h.core.pos (base_block h.base le_rfl (by omega) (Nat.ModEq.refl _))
      (base_block k.base hle (h.overlap k hg) hr.symm)

private theorem gap_five (h : z ≡ w [MOD d]) (he : z/d%5 = w/d%5) (_hd : 0 < d)
    (hlt : z < w) : z+5*d ≤ w := by
  have hm := Nat.mod_add_div z d
  have hn := Nat.mod_add_div w d
  change z%d = w%d at h
  have hle : z/d < w/d := by
    by_contra! he'
    have := Nat.mul_le_mul_left d he'
    omega
  have hh := Nat.mul_le_mul_left d (show z/d+5 ≤ w/d by omega)
  rw [Nat.mul_add,mul_comm d 5] at hh
  omega

private theorem short_gap (h : NearLabel A P a b d z v) (k : NearLabel B Q c e d w v)
    (hg : (a+7*d ≤ v ↔ c+7*d ≤ v)) (hr : a ≡ c [MOD d])
    (ho : (z < a ↔ w < c)) (hz : z ∉ B) (hw : w ∉ A) : ¬z+5*d ≤ w := by
  intro hle
  obtain ⟨hz₁,hz₂⟩ := h.close
  obtain ⟨hw₁,hw₂⟩ := k.close
  have hz' := h.lattice z (mem_sdiff.mp h.extra).1
  have hw' := k.lattice w (mem_sdiff.mp k.extra).1
  have he := k.overlap h hg.symm
  by_cases hl : z < a
  · exact hw (h.core.sub ((h.base.mem w).mpr ⟨by omega,by omega,hr.trans hw'⟩))
  have hgt : b < z := lt_of_not_ge fun h₁ =>
    (mem_sdiff.mp h.extra).2 ((h.base.mem z).mpr ⟨by omega,h₁,hz'⟩)
  exact hz (k.core.sub ((k.base.mem z).mpr ⟨by omega,by omega,hr.symm.trans hz'⟩))

theorem label_unique (h : NearLabel A P a b d z v) (k : NearLabel B Q c e d w v)
    (hg : (a+7*d ≤ v ↔ c+7*d ≤ v)) (ho : (z < a ↔ w < c)) (he : z/d%5 = w/d%5)
    (hap : NonemptyAP (A ∩ B)) : False := by
  have hn : (A ∩ B).Nonempty := by
    obtain ⟨u,t,l,_,hl,hr⟩ := hap
    exact ⟨_,(hr _).mpr ⟨0,hl,rfl⟩⟩
  obtain ⟨x,hx⟩ := hn
  have hr := (h.lattice x (mem_inter.mp hx).1).trans (k.lattice x (mem_inter.mp hx).2).symm
  have hz : z ∉ B := disjoint_left.mp (h.core.excludes k.core.sub hap (h.shared k hg hr)) h.extra
  have hw : w ∉ A := disjoint_left.mp (k.core.excludes h.core.sub (by rwa [inter_comm])
    (k.shared h hg.symm hr.symm)) k.extra
  have hh := (h.lattice z (mem_sdiff.mp h.extra).1).symm.trans
    (hr.trans (k.lattice w (mem_sdiff.mp k.extra).1))
  rcases lt_trichotomy z w with hl|hl|hl
  · exact short_gap h k hg hr ho hz hw (gap_five hh he h.core.pos hl)
  · exact hz (hl.symm ▸ (mem_sdiff.mp k.extra).1)
  · exact short_gap k h hg.symm hr.symm ho.symm hw hz (gap_five hh.symm he.symm k.core.pos hl)

#print axioms label_unique
end Erdos272.Nonstarred.Cutoff820.AllOrders
