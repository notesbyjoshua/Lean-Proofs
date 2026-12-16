import Nonstarred.InducedPaths.Gap
import Nonstarred.NearStarLean.RootedBudget
import Mathlib.Data.Finset.Max

namespace Erdos272.Nonstarred

open Finset

theorem defective_triple_on_gap {A : Finset ℕ} {u v : ℕ} (hA : ¬ NonemptyAP A)
    (hu : u ∈ A) (hv : v ∈ A) (huv : u < v)
    (hgap : ∀ x ∈ A, u < x → x < v → False) :
    (∃ x, DefectiveTriple A x u v) ∨ (∃ x, DefectiveTriple A u v x) := by
  by_contra! hno
  have hleft {x : ℕ} (hx : x ∈ A) (hxu : x < u) : tripleHull x u v ⊆ A := by
    by_contra h
    exact hno.1 x ⟨hxu,huv,hx,hu,hv,h⟩
  have hright {x : ℕ} (hx : x ∈ A) (hvx : v < x) : tripleHull u v x ⊆ A := by
    by_contra h
    exact hno.2 x ⟨huv,hvx,hu,hv,hx,h⟩
  let d := v-u
  have hd : 0 < d := by dsimp [d]; omega
  have hmultLeft {x : ℕ} (hx : x ∈ A) (hxu : x ≤ u) : d ∣ u-x := by
    rcases lt_or_eq_of_le hxu with h | rfl
    · have he := left_gap_hull_step huv h hgap (hleft hx h)
      change v-u ∣ u-x
      rw [← he]
      exact Nat.gcd_dvd_left _ _
    · simp
  have hmultRight {x : ℕ} (hx : x ∈ A) (hux : u ≤ x) : d ∣ x-u := by
    rcases lt_trichotomy x v with h | rfl | h
    · by_cases he : x = u
      · simp [he]
      · exact (hgap x hx (lt_of_le_of_ne hux (Ne.symm he)) h).elim
    · exact dvd_refl _
    · have he := right_gap_hull_step huv h hgap (hright hx h)
      change v-u ∣ x-u
      rw [← he]
      exact Nat.gcd_dvd_right _ _
  have hne : A.Nonempty := ⟨u,hu⟩
  let a := A.min' hne
  let b := A.max' hne
  have ha : a ∈ A := min'_mem _ _
  have hb : b ∈ A := max'_mem _ _
  have hau : a ≤ u := min'_le _ _ hu
  have hvb : v ≤ b := le_max' _ _ hv
  have hda := hmultLeft ha hau
  have hset : ∀ x : ℕ, x ∈ A ↔ a ≤ x ∧ x ≤ b ∧ d ∣ x-a := by
    intro x
    constructor
    · intro hx
      have hax : a ≤ x := min'_le _ _ hx
      refine ⟨hax, le_max' _ _ hx, ?_⟩
      by_cases hux : u ≤ x
      · have he : (u-a)+(x-u) = x-a := by omega
        exact he ▸ Nat.dvd_add hda (hmultRight hx hux)
      · have he : (u-a)-(u-x) = x-a := by omega
        exact he ▸ Nat.dvd_sub hda (hmultLeft hx (by omega))
    · rintro ⟨hax,hxb,hdiv⟩
      by_cases hxu : x ≤ u
      · rcases lt_or_eq_of_le hau with h | h
        · apply hleft ha h
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hax,hxu.trans huv.le⟩,
            (left_gap_hull_step huv h hgap (hleft ha h)).symm ▸ hdiv⟩
        · have he : x = u := by omega
          exact he.symm ▸ hu
      · by_cases hxv : x ≤ v
        · have he : (x-a)-(u-a) = x-u := by omega
          have hdx : d ∣ x-u := he ▸ Nat.dvd_sub hdiv hda
          have hl : d ≤ x-u := Nat.le_of_dvd (by omega) hdx
          have heq : x = v := by dsimp [d] at hl; omega
          exact heq.symm ▸ hv
        · have h : v < b := by omega
          have he : (x-a)-(u-a) = x-u := by omega
          have hdx : d ∣ x-u := he ▸ Nat.dvd_sub hdiv hda
          apply hright hb h
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hxb⟩,
            (right_gap_hull_step huv h hgap (hright hb h)).symm ▸ hdx⟩
  have hab : a ≤ b := by omega
  obtain ⟨m,hm⟩ := ((hset b).mp hb).2.2
  have hb' : b = a+m*d := by rw [Nat.mul_comm m d]; omega
  apply hA
  refine ⟨a,d,m+1,hd,by omega,fun x => ?_⟩
  rw [hset]
  constructor
  · rintro ⟨hax,hxb,i,hi⟩
    have hx : x = a+i*d := by rw [Nat.mul_comm i d]; omega
    have him : i*d ≤ m*d := by omega
    exact ⟨i, by have := Nat.le_of_mul_le_mul_right him hd; omega, hx⟩
  · rintro ⟨i,hi,rfl⟩
    have him := Nat.mul_le_mul_right d (show i ≤ m by omega)
    exact ⟨by omega, by omega, by simp [Nat.mul_comm]⟩

theorem rooted_defective_triple {A : Finset ℕ} {c : ℕ} (hA : ¬ NonemptyAP A)
    (hc : c ∈ A) :
    ∃ x y z, DefectiveTriple A x y z ∧ (c = x ∨ c = y ∨ c = z) := by
  let R := A.filter fun x => c < x
  by_cases hR : R.Nonempty
  · let v := R.min' hR
    have hv : v ∈ R := min'_mem R hR
    have ⟨hvA,hcv⟩ := mem_filter.mp hv
    have hg : ∀ x ∈ A, c < x → x < v → False := by
      intro x hx hcx hxv
      exact (not_lt_of_ge (min'_le R x (mem_filter.mpr ⟨hx,hcx⟩))) hxv
    rcases defective_triple_on_gap hA hc hvA hcv hg with ⟨x,hx⟩ | ⟨x,hx⟩
    · exact ⟨x,c,v,hx,Or.inr (Or.inl rfl)⟩
    · exact ⟨c,v,x,hx,Or.inl rfl⟩
  · let L := A.filter fun x => x < c
    have hL : L.Nonempty := by
      by_contra hn
      have he : A = {c} := by
        ext x
        simp only [mem_singleton]
        refine ⟨fun hx => ?_, fun h => h.symm ▸ hc⟩
        rcases lt_trichotomy x c with h | h | h
        · exact (hn ⟨x, mem_filter.mpr ⟨hx,h⟩⟩).elim
        · exact h
        · exact (hR ⟨x, mem_filter.mpr ⟨hx,h⟩⟩).elim
      apply hA
      rw [he]
      exact ⟨c,1,1,by decide,by decide,by simp⟩
    let u := L.max' hL
    have hu : u ∈ L := max'_mem L hL
    have ⟨huA,huc⟩ := mem_filter.mp hu
    have hg : ∀ x ∈ A, u < x → x < c → False := by
      intro x hx hux hxc
      exact (not_lt_of_ge (le_max' L x (mem_filter.mpr ⟨hx,hxc⟩))) hux
    rcases defective_triple_on_gap hA huA hc huc hg with ⟨x,hx⟩ | ⟨x,hx⟩
    · exact ⟨x,u,c,hx,Or.inr (Or.inr rfl)⟩
    · exact ⟨u,c,x,hx,Or.inr (Or.inl rfl)⟩


theorem nonAP_rooted_charges {n c : ℕ} {F Z : Finset (Finset ℕ)}
    (hF : Admissible n F) (hZ : Z ⊆ rootedLarge F c)
    (hNonAP : ∀ A ∈ Z, ¬ NonemptyAP A) :
    ∃ Q ⊆ (noncentralGround n c).powersetCard 2, Q.card = Z.card ∧
      (∀ S ∈ Q, insert c S ∉ F) ∧
      (∀ S ∈ Q, ∃ A ∈ Z, ∀ B ∈ F, insert c S ⊆ B → B = A) := by
  apply private_rooted_charges hF hZ
  intro A hA
  have hA' := (mem_filter.mp (hZ hA)).1
  have ⟨hAF,hcA⟩ := mem_filter.mp hA'
  obtain ⟨x,y,z,ht,hc⟩ := rooted_defective_triple (hNonAP A hA) hcA
  have hdef := ht
  obtain ⟨hxy,hyz,hxA,hyA,hzA,_⟩ := hdef
  let T : Finset ℕ := {x,y,z}
  have hcT : c ∈ T := by simpa [T] using hc
  have hT : T.card = 3 := by
    dsimp [T]
    rw [card_insert_of_not_mem (by simp [hxy.ne, (hxy.trans hyz).ne]), card_pair hyz.ne]
  have hTA : T ⊆ A := by
    intro w hw
    simp only [T,mem_insert,mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  refine ⟨T.erase c, mem_powersetCard.mpr ⟨?_, ?_⟩,
    x,y,z,insert_erase hcT,ht⟩
  · intro w hw
    obtain ⟨hne,hmem⟩ := mem_erase.mp hw
    exact mem_erase.mpr ⟨hne, mem_Icc.mpr (hF.1.1.1 A hAF w (hTA hmem))⟩
  · rw [card_erase_of_mem hcT,hT]


theorem rooted_nonAP_budget {n c : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hNonAP : ∀ A ∈ rootedLarge F c, ¬ NonemptyAP A) :
    (rootedMembers F c).card + (omittedPoints n F c).card ≤ n.choose 2 := by
  obtain ⟨Q,hground,hcard,hforbid,_⟩ := nonAP_rooted_charges hF
    (show rootedLarge F c ⊆ rootedLarge F c from Subset.rfl) hNonAP
  simpa using rooted_pair_budget hF hc hground hforbid
    (show (rootedLarge F c).card ≤ Q.card+0 by omega)

#print axioms rooted_nonAP_budget
#print axioms rooted_defective_triple
#print axioms nonAP_rooted_charges

end Erdos272.Nonstarred
