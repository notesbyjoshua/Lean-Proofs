import Nonstarred.OneSidedAssemblyLean.APCatalogue

namespace Erdos272.Nonstarred

open Finset

noncomputable def retainedOneSidedAPs (n c L R : ℕ) (F : Finset (Finset ℕ)) : Finset (Finset ℕ) := by
  classical
  exact F.filter NonemptyAP \ deletedEndpointMembers F {c,L,R} n

structure APLabels where
  left : Finset ℕ → ℕ
  right : Finset ℕ → ℕ
  step : Finset ℕ → ℕ
  len : Finset ℕ → ℕ

def APLabels.endpoints (p : APLabels) (A : Finset ℕ) : ℕ × ℕ := (p.left A,p.right A)

def APLabels.Rep (p : APLabels) (A : Finset ℕ) : Prop :=
  0 < p.step A ∧ 2 ≤ p.len A ∧
  p.right A = p.left A+(p.len A-1)*p.step A ∧
  ∀ x, x ∈ A ↔ ∃ i < p.len A, x = p.left A+i*p.step A

def APLabels.progression (p : APLabels) (A : Finset ℕ) (h : p.Rep A) : MemberProgression A :=
  ⟨p.left A,p.step A,p.len A,h.1,h.2.1,h.2.2.2⟩

theorem APLabels.right_eq_stop {p : APLabels} {A : Finset ℕ} (h : p.Rep A) :
    p.right A = (p.progression A h).stop := h.2.2.1

theorem APLabels.injective_on_step {p : APLabels} {A B : Finset ℕ} (ha : p.Rep A) (hb : p.Rep B)
    (hstep : p.step A = p.step B) (he : p.endpoints A = p.endpoints B) : A = B := by
  have hleft : p.left A = p.left B := congrArg Prod.fst he
  have hright : p.right A = p.right B := congrArg Prod.snd he
  ext x
  rw [(p.progression A ha).mem_iff x,(p.progression B hb).mem_iff x]
  change (p.left A ≤ x ∧ x ≤ (p.progression A ha).stop ∧ p.step A ∣ x-p.left A) ↔
    (p.left B ≤ x ∧ x ≤ (p.progression B hb).stop ∧ p.step B ∣ x-p.left B)
  rw [← APLabels.right_eq_stop ha,← APLabels.right_eq_stop hb,hleft,hright,hstep]

theorem retained_ap_labels {n c L R : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F) :
    ∃ p : APLabels, ∀ A ∈ retainedOneSidedAPs n c L R F, p.Rep A := by
  classical
  let S := retainedOneSidedAPs n c L R F
  have hex (A : Finset ℕ) : ∃ a b d k : ℕ, A ∈ S →
      0 < d ∧ 2 ≤ k ∧ b = a+(k-1)*d ∧ ∀ x, x ∈ A ↔ ∃ i < k, x = a+i*d := by
    by_cases hA : A ∈ S
    · obtain ⟨hAF,hAP⟩ := mem_filter.mp (mem_sdiff.mp hA).1
      obtain ⟨p⟩ := member_progression_exists hF hAF hAP
      exact ⟨p.start,p.stop,p.step,p.len,fun _ => ⟨p.step_pos,p.len_two,rfl,p.spec⟩⟩
    · exact ⟨0,0,0,0,fun h => (hA h).elim⟩
  choose a b d k hp using hex
  exact ⟨⟨a,b,d,k⟩,hp⟩

theorem retained_ap_ranges {n c L R : ℕ} {F : Finset (Finset ℕ)} {A B : Finset ℕ}
    (hF : Admissible n F) (hcL : c < L) (hLR : L ≤ R)
    (hB : B ∈ F) (hBL : ∀ x ∈ B, L ≤ x)
    (hmin : ∀ A ∈ apAvoiders F c, ∀ x ∈ A, (∀ y ∈ A, x ≤ y) → x ∈ Icc 1 L)
    (hmax : ∀ A ∈ apAvoiders F c, ∀ x ∈ A, (∀ y ∈ A, y ≤ x) → x ∈ Icc R n)
    (hA : A ∈ retainedOneSidedAPs n c L R F) {p : APLabels} (hp : p.Rep A) :
    p.left A ∈ Icc 1 L ∧ p.right A ∈ Ioc L n ∧ p.step A ∈ Icc 1 (n-1) ∧
    (c ∈ A → p.left A ≤ c) ∧
    (c ∉ A → R < p.right A) ∧
    (p.step A = 1 → c ∉ A → c < p.left A) := by
  classical
  obtain ⟨hAPmem,hdel⟩ := mem_sdiff.mp hA
  obtain ⟨hAF,hAP⟩ := mem_filter.mp hAPmem
  let a := p.left A
  let b := p.right A
  let P := p.progression A hp
  have ha : a ∈ A := P.start_mem
  have hb : b ∈ A := by change p.right A ∈ A; rw [APLabels.right_eq_stop hp]; exact P.stop_mem
  have has (x : ℕ) (hx : x ∈ A) : a ≤ x := (P.bounds hx).1
  have hbs (x : ℕ) (hx : x ∈ A) : x ≤ b := by
    change x ≤ p.right A
    rw [APLabels.right_eq_stop hp]
    exact (P.bounds hx).2
  have hbNot : b ∉ ({c,L,R} : Finset ℕ) := by
    intro hbX
    apply hdel
    simp only [deletedEndpointMembers,mem_filter]
    refine ⟨hAF,b,hbX,p.step A,mem_Icc.mpr ⟨hp.1,(P.step_bound hF hAF).trans (Nat.sub_le _ _)⟩,?_⟩
    exact ⟨p.left A,p.len A,hp.2.1,Or.inr hp.2.2.1,hp.2.2.2⟩
  have hbL : L < b := by
    obtain ⟨x,hx⟩ := admissible_pair_meets hF hAF hB
    have hle := (hBL x (mem_inter.mp hx).2).trans (hbs x (mem_inter.mp hx).1)
    refine lt_of_le_of_ne hle (fun he => hbNot (by simp [← he]))
  have hav (h : c ∉ A) : A ∈ apAvoiders F c := mem_filter.mpr ⟨mem_filter.mpr ⟨hAF,h⟩,hAP⟩
  have haL : a ≤ L := by
    by_cases hc : c ∈ A
    · exact (has c hc).trans hcL.le
    · exact (mem_Icc.mp (hmin A (hav hc) a ha has)).2
  have hab : 1 ≤ a := (hF.1.1.1 A hAF _ ha).1
  have hbn : b ≤ n := (hF.1.1.1 A hAF _ hb).2
  have hd : p.step A ≤ n-1 := P.step_bound hF hAF
  refine ⟨mem_Icc.mpr ⟨hab,haL⟩,mem_Ioc.mpr ⟨hbL,hbn⟩,mem_Icc.mpr ⟨hp.1,hd⟩,
    has c,?_,?_⟩
  · intro h
    have hle := (mem_Icc.mp (hmax A (hav h) b hb hbs)).1
    have hne : R ≠ b := fun he => hbNot (by rw [← he]; simp)
    exact lt_of_le_of_ne hle hne
  · intro hd₁ h
    by_cases hlt : c < p.left A
    · exact hlt
    · exfalso
      apply h
      rw [P.interval_of_step_one hd₁]
      exact mem_Icc.mpr ⟨Nat.le_of_not_gt hlt,by
        rw [← APLabels.right_eq_stop hp]; exact hcL.le.trans hbL.le⟩

#print axioms retained_ap_labels
#print axioms retained_ap_ranges

end Erdos272.Nonstarred
