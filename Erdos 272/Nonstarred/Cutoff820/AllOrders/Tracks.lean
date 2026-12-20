import Nonstarred.Cutoff820.ExteriorWitnesses

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset

structure Base (P : Finset ℕ) (u v m : ℕ) : Prop where
  pos : 0 < m
  step : m ∣ v-u
  len : u+m ≤ v
  mem : ∀ x, x ∈ P ↔ u ≤ x ∧ x ≤ v ∧ u ≡ x [MOD m]

theorem base_of_ap {P : Finset ℕ} (hp : NonemptyAP P) (hl : 2 ≤ P.card) :
    ∃ u v m, Base P u v m := by
  obtain ⟨u,m,k,hm,hk,hr⟩ := hp
  have hk2 : 2 ≤ k := by
    by_contra! h
    have hs : P ⊆ {u} := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := (hr x).mp hx
      simp [show i = 0 by omega]
    have := card_le_card hs
    rw [card_singleton] at this
    omega
  refine ⟨u,u+(k-1)*m,m,hm,by simp,?_,?_⟩
  · have := Nat.le_mul_of_pos_left m (show 0 < k-1 by omega)
    omega
  intro x
  rw [hr]
  constructor
  · rintro ⟨i,hi,rfl⟩
    have := Nat.mul_le_mul_right m (show i ≤ k-1 by omega)
    exact ⟨by omega,by omega,by simp [Nat.ModEq]⟩
  · rintro ⟨h1,h2,h3⟩
    obtain ⟨i,hi⟩ := (Nat.modEq_iff_dvd' h1).mp h3
    rw [mul_comm] at hi
    refine ⟨i,?_,by omega⟩
    have : i ≤ k-1 := (Nat.mul_le_mul_right_iff hm).mp (by omega)
    omega

variable {P A B : Finset ℕ} {u v m d z : ℕ}

theorem Base.ends (h : Base P u v m) : u ∈ P ∧ u+m ∈ P ∧ v ∈ P := by
  have h1 := h.len
  exact ⟨(h.mem _).mpr ⟨le_rfl,by omega,Nat.ModEq.refl _⟩,
    (h.mem _).mpr ⟨by omega,h1,by simp [Nat.ModEq]⟩,
    (h.mem _).mpr ⟨by omega,le_rfl,(Nat.modEq_iff_dvd' (by omega)).mpr h.step⟩⟩

structure Track (A : Finset ℕ) (u v m d z : ℕ) : Prop where
  dvd : d ∣ m
  residue : u ≡ z [MOD d]
  fill : ∀ x, min u z ≤ x → x ≤ max v z → u ≡ x [MOD d] → x ∈ A

def Supported (A : Finset ℕ) (u v m : ℕ) : Prop :=
  ∀ z ∈ A, ∃ d, Track A u v m d z

theorem Track.run (h : Track A u v m d z) : positiveRun A u v d := by
  intro x hx hd
  obtain ⟨hl,hr⟩ := mem_Icc.mp hx
  exact h.fill x (by omega) (by omega) ((Nat.modEq_iff_dvd' hl).mpr hd)

theorem common_track (base : Base P u v m) (ha : P ⊆ A) (hb : P ⊆ B)
    (hap : NonemptyAP (A ∩ B)) (haz : z ∈ A) (hbz : z ∈ B) :
    ∃ d, Track A u v m d z ∧ ∀ i, u+i ∈ A → u+i ∈ B → d ∣ i := by
  obtain ⟨a,d,k,hd,_,hr⟩ := hap
  have hmod x (hx : x ∈ A ∩ B) : a ≡ x [MOD d] := by
    obtain ⟨i,_,rfl⟩ := (hr x).mp hx
    simp [Nat.ModEq]
  have hs : P ⊆ A ∩ B := subset_inter ha hb
  have hu := hmod u (hs base.ends.1)
  have hi i (ha' : u+i ∈ A) (hb' : u+i ∈ B) : d ∣ i := by
    have := (Nat.modEq_iff_dvd' (Nat.le_add_right u i)).mp
      (hu.symm.trans (hmod _ (mem_inter.mpr ⟨ha',hb'⟩)))
    simpa using this
  have hz := mem_inter.mpr ⟨haz,hbz⟩
  refine ⟨d,⟨hi m (ha base.ends.2.1) (hb base.ends.2.1),hu.symm.trans (hmod z hz),?_⟩,hi⟩
  intro x hl hh hux
  have hlo (y) (hy : y ∈ A ∩ B) : a ≤ y := by
    obtain ⟨i,_,rfl⟩ := (hr y).mp hy
    omega
  have hhi (y) (hy : y ∈ A ∩ B) : y < a+k*d := by
    obtain ⟨i,hi',rfl⟩ := (hr y).mp hy
    have := Nat.mul_lt_mul_of_pos_right hi' hd
    omega
  have hax : a ≤ x := le_trans (le_min (hlo u (hs base.ends.1)) (hlo z hz)) hl
  have hxk := hh.trans_lt (max_lt (hhi v (hs base.ends.2.2)) (hhi z hz))
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' hax).mp (hu.trans hux)
  rw [mul_comm] at hj
  exact (mem_inter.mp ((hr x).mpr ⟨j,(Nat.mul_lt_mul_right hd).mp (by omega),by omega⟩)).1

theorem full_track_ap (h : 0 < d) (huv : u ≤ v) (hu : u ∈ A) (hall : ∀ z ∈ A, Track A u v m d z) :
    NonemptyAP A := by
  have hn : A.Nonempty := ⟨u,hu⟩
  let a := A.min' hn
  let b := A.max' hn
  have ha : a ∈ A := min'_mem A hn
  have hb : b ∈ A := max'_mem A hn
  refine ⟨a,d,(b-a)/d+1,h,Nat.succ_pos _,?_⟩
  intro x
  constructor
  · intro hx
    have h1 : a ≤ x := min'_le A x hx
    have h2 : x ≤ b := le_max' A x hx
    obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' h1).mp
      ((hall a ha).residue.symm.trans (hall x hx).residue)
    rw [mul_comm] at hj
    exact ⟨j,Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le h).mpr (by omega)),by omega⟩
  · rintro ⟨i,hi,rfl⟩
    have h1 := (Nat.le_div_iff_mul_le h).mp (Nat.le_of_lt_succ hi)
    have h2 : a ≤ b := min'_le A b hb
    have hr := (hall a ha).residue.trans (show a ≡ a+i*d [MOD d] by simp [Nat.ModEq])
    by_cases ht : a+i*d ≤ u
    · exact (hall a ha).fill _ (by omega) (by omega) hr
    · exact (hall b hb).fill _ (by omega) (by omega) hr

#print axioms common_track
end Erdos272.Nonstarred.Cutoff820.AllOrders
