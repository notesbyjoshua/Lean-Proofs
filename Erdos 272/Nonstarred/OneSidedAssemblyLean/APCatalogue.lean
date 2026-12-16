import Nonstarred.CenterCountsLean.EndpointDeletion
import Nonstarred.MixedAvoiderLean.OneSidedActual

namespace Erdos272.Nonstarred

open Finset

structure MemberProgression (A : Finset ℕ) where
  start : ℕ
  step : ℕ
  len : ℕ
  step_pos : 0 < step
  len_two : 2 ≤ len
  spec : ∀ z, z ∈ A ↔ ∃ i < len, z = start+i*step

def MemberProgression.stop {A : Finset ℕ} (p : MemberProgression A) : ℕ :=
  p.start+(p.len-1)*p.step

theorem MemberProgression.start_mem {A : Finset ℕ} (p : MemberProgression A) : p.start ∈ A :=
  (p.spec _).mpr ⟨0,by have := p.len_two; omega,by simp⟩

theorem MemberProgression.stop_mem {A : Finset ℕ} (p : MemberProgression A) : p.stop ∈ A :=
  (p.spec _).mpr ⟨p.len-1,by have := p.len_two; omega,rfl⟩

theorem MemberProgression.bounds {A : Finset ℕ} (p : MemberProgression A) {x : ℕ}
    (hx : x ∈ A) : p.start ≤ x ∧ x ≤ p.stop := by
  obtain ⟨i,hi,he⟩ := (p.spec x).mp hx
  have ht := Nat.mul_le_mul_right p.step (show i ≤ p.len-1 by omega)
  simp only [MemberProgression.stop,he]
  omega

theorem MemberProgression.mem_iff {A : Finset ℕ} (p : MemberProgression A) (x : ℕ) :
    x ∈ A ↔ p.start ≤ x ∧ x ≤ p.stop ∧ p.step ∣ x-p.start := by
  constructor
  · intro hx
    obtain ⟨i,_,he⟩ := (p.spec x).mp hx
    refine ⟨(p.bounds hx).1,(p.bounds hx).2,?_⟩
    rw [he,Nat.add_sub_cancel_left]
    exact dvd_mul_left _ _
  · rintro ⟨hl,hu,i,hi⟩
    rw [Nat.mul_comm p.step i] at hi
    have hle : i*p.step ≤ (p.len-1)*p.step := by dsimp [MemberProgression.stop] at hu; omega
    have hil := Nat.le_of_mul_le_mul_right hle p.step_pos
    exact (p.spec x).mpr ⟨i,by have := p.len_two; omega,by omega⟩

theorem MemberProgression.step_bound {n : ℕ} {F : Finset (Finset ℕ)} {A : Finset ℕ}
    (hF : Admissible n F) (hA : A ∈ F) (p : MemberProgression A) : p.step ≤ n-1 := by
  have h₁ := (hF.1.1.1 A hA _ p.start_mem).1
  have h₂ := (hF.1.1.1 A hA (p.start+p.step)
    ((p.spec _).mpr ⟨1,by have := p.len_two; omega,by simp⟩)).2
  omega

theorem MemberProgression.interval_of_step_one {A : Finset ℕ} (p : MemberProgression A)
    (hd : p.step = 1) : A = Icc p.start p.stop := by
  ext x
  simp [p.mem_iff,hd,mem_Icc]

theorem MemberProgression.as_nonemptyAP {A : Finset ℕ} (p : MemberProgression A) :
    NonemptyAP A :=
  ⟨p.start,p.step,p.len,p.step_pos,by have := p.len_two; omega,p.spec⟩

theorem member_progression_exists {n : ℕ} {F : Finset (Finset ℕ)} {A : Finset ℕ}
    (hF : Admissible n F) (hA : A ∈ F) (hAP : NonemptyAP A) :
    Nonempty (MemberProgression A) := by
  obtain ⟨a,d,k,hd,hk,hrep⟩ := hAP
  have h₂ : 2 ≤ k := by
    have ha := rooted_card_ge_two hF hA
    by_contra! ht
    have he : A = {a} := by
      ext y
      simp only [hrep,mem_singleton]
      constructor
      · rintro ⟨i,hi,rfl⟩
        have he : i = 0 := by omega
        simp [he]
      · rintro rfl
        exact ⟨0,hk,by simp⟩
    simp [he] at ha
  exact ⟨⟨a,d,k,hd,h₂,hrep⟩⟩

theorem admissible_pair_meets {n : ℕ} {F : Finset (Finset ℕ)} (hF : Admissible n F)
    {A B : Finset ℕ} (hA : A ∈ F) (hB : B ∈ F) : (A∩B).Nonempty := by
  by_cases he : A = B
  · subst B
    simpa using (nonempty_iff_ne_empty.mpr (hF.1.2 A hA))
  · exact nonempty_iff_ne_empty.mpr (nonemptyAP_ne_empty (hF.1.1.2 A hA B hB he))

theorem one_sided_attained_ends {n c : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F) (hside : ∃ B ∈ apAvoiders F c, ∀ x ∈ B, c < x) :
    ∃ L R : ℕ, c < L ∧ L ≤ R ∧ R ≤ n ∧
      (∀ A ∈ apAvoiders F c, ∀ x ∈ A, (∀ y ∈ A, x ≤ y) → x ∈ Icc 1 L) ∧
      (∀ A ∈ apAvoiders F c, ∀ x ∈ A, (∀ y ∈ A, y ≤ x) → x ∈ Icc R n) ∧
      (∃ A ∈ apAvoiders F c, L ∈ A ∧ ∀ x ∈ A, L ≤ x) ∧
      (∃ A ∈ apAvoiders F c, R ∈ A ∧ ∀ x ∈ A, x ≤ R) := by
  classical
  obtain ⟨B,hB,hBc⟩ := hside
  let S := apAvoiders F c
  have hsub : S ⊆ F := (filter_subset _ _).trans (filter_subset _ _)
  have hn A (hA : A ∈ S) : A.Nonempty := nonempty_iff_ne_empty.mpr (hF.1.2 A (hsub hA))
  let lo := fun A : Finset ℕ => A.min.getD 0
  let hi := fun A : Finset ℕ => A.max.getD 0
  have hlow A (hA : A ∈ S) : lo A = A.min' (hn A hA) := by
    change A.min.getD 0 = _
    rw [← coe_min' (hn A hA)]
    rfl
  have hhigh A (hA : A ∈ S) : hi A = A.max' (hn A hA) := by
    change A.max.getD 0 = _
    rw [← coe_max' (hn A hA)]
    rfl
  have hlo A (hA : A ∈ S) : lo A ∈ A := by rw [hlow A hA]; exact min'_mem _ _
  have hhi A (hA : A ∈ S) : hi A ∈ A := by rw [hhigh A hA]; exact max'_mem _ _
  have hle A (hA : A ∈ S) x (hx : x ∈ A) : lo A ≤ x := by rw [hlow A hA]; exact min'_le _ _ hx
  have hge A (hA : A ∈ S) x (hx : x ∈ A) : x ≤ hi A := by rw [hhigh A hA]; exact le_max' _ _ hx
  obtain ⟨U,hU,hmax⟩ := exists_max_image S lo ⟨B,hB⟩
  obtain ⟨V,hV,hmin⟩ := exists_min_image S hi ⟨B,hB⟩
  obtain ⟨x,hx⟩ := admissible_pair_meets hF (hsub hU) (hsub hV)
  refine ⟨lo U,hi V,(hBc _ (hlo B hB)).trans_le (hmax B hB),
    (hle U hU x (mem_inter.mp hx).1).trans (hge V hV x (mem_inter.mp hx).2),
    (hF.1.1.1 V (hsub hV) _ (hhi V hV)).2,?_,?_,
    ⟨U,hU,hlo U hU,hle U hU⟩,⟨V,hV,hhi V hV,hge V hV⟩⟩
  · intro A hA y hy hmin'
    exact mem_Icc.mpr ⟨(hF.1.1.1 A (hsub hA) y hy).1,
      (hmin' _ (hlo A hA)).trans (hmax A hA)⟩
  · intro A hA y hy hmax'
    exact mem_Icc.mpr ⟨(hmin A hA).trans (hmax' _ (hhi A hA)),
      (hF.1.1.1 A (hsub hA) y hy).2⟩

#print axioms one_sided_attained_ends

end Erdos272.Nonstarred
