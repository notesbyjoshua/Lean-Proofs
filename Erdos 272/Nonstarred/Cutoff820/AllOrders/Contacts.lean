import Nonstarred.Cutoff820.AllOrders.Jain
import Nonstarred.Cutoff820.LargeOmitter.Cover

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
variable {n x y : ℕ} {F S : Finset (Finset ℕ)} {U B : Finset ℕ}

theorem jain_pair (hF : Admissible n F) (hs : S ⊆ crookedMembers F)
    (hxy : x ≠ y) (h : ∀ A ∈ S, x ∈ A ∧ y ∈ A) (hu : ∀ A ∈ S, A ⊆ U) :
    S.card ≤ U.card - 2 := by
  classical
  rcases S.eq_empty_or_nonempty with he | ⟨D,hd⟩
  · simp [he]
  have hf : S ⊆ F := hs.trans (filter_subset _ _)
  have hp : ∀ A ∈ S, ({x,y} : Finset ℕ) ⊆ A := by
    intro A ha
    simp [insert_subset_iff,(h A ha).1,(h A ha).2]
  have hc := card_pair hxy
  have hh := jain_board (nonemptyAP_of_card_le_two ⟨x,by simp⟩ hc.le) hc.ge
    (fun A ha C hb => hF.1.1.2 A (hf ha) C (hf hb)) hu hp
    (fun _ ha => (mem_filter.mp (hs ha)).2)
  rwa [card_sdiff ((hp D hd).trans (hu D hd)),hc] at hh

/-- First contact on a retained board, preserving the original AP coordinates. -/
theorem first_contact (hF : Admissible n F) (hs : S ⊆ crookedMembers F)
    (hu : ∀ A ∈ S, A ⊆ U) (hb : B ⊆ U) (hx : x ∈ U) (hxb : x ∉ B)
    (hr : ∀ A ∈ S, x ∈ A) (hm : ∀ A ∈ S, (A ∩ B).Nonempty) :
    S.card + B.card.choose 2 ≤ B.card * (U.card - 2) := by
  classical
  induction B using Finset.induction_on generalizing U S with
  | empty =>
    have he : S = ∅ := eq_empty_iff_forall_not_mem.mpr fun A ha => by
      have hh := hm A ha
      simp at hh
    simp [he]
  | @insert y B hy ih =>
    have hyu := hb (mem_insert_self y B)
    obtain ⟨hxy,hxb'⟩ := not_or.mp (mt mem_insert.mpr hxb)
    let T := S.filter (fun A => y ∈ A)
    have ht : T ⊆ S := filter_subset _ _
    have h₁ := jain_pair hF (ht.trans hs) hxy
      (fun A ha => ⟨hr A (ht ha),(mem_filter.mp ha).2⟩) (fun A ha => hu A (ht ha))
    have sub : S \ T ⊆ S := sdiff_subset
    have miss (A) (ha : A ∈ S \ T) : y ∉ A :=
      fun h => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨sub ha,h⟩)
    have h₂ := ih (U := U.erase y) (sub.trans hs)
      (fun A ha z hz => mem_erase.mpr ⟨fun e => miss A ha (e ▸ hz),hu A (sub ha) hz⟩)
      (fun z hz => mem_erase.mpr ⟨fun e => hy (e ▸ hz),hb (mem_insert_of_mem hz)⟩)
      (mem_erase.mpr ⟨hxy,hx⟩) hxb' (fun A ha => hr A (sub ha)) (by
        intro A ha
        obtain ⟨z,hz⟩ := hm A (sub ha)
        obtain ⟨ha',hz⟩ := mem_inter.mp hz
        exact ⟨z,mem_inter.mpr ⟨ha',(mem_insert.mp hz).resolve_left
          (fun e => miss A ha (e ▸ ha'))⟩⟩)
    rw [card_erase_of_mem hyu] at h₂
    have hsize := card_le_card (insert_subset hx hb)
    rw [card_insert_of_not_mem hxb,card_insert_of_not_mem hy] at hsize
    have he : B.card * (U.card-2) = B.card * (U.card-1-2) + B.card := by
      by_cases h : B.card = 0
      · simp [h]
      rw [show U.card-2 = U.card-1-2+1 by omega,Nat.mul_add,mul_one]
    have hc := card_sdiff_add_card_eq_card ht
    rw [card_insert_of_not_mem hy,Nat.choose_succ_succ' B.card 1,Nat.choose_one_right,Nat.add_mul,one_mul,he]
    rw [show (1:ℕ)+1 = 2 from rfl]
    omega

#print axioms jain_pair
#print axioms first_contact
end Erdos272.Nonstarred.Cutoff820.AllOrders

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
variable {n x y : ℕ} {F S : Finset (Finset ℕ)} {U B : Finset ℕ}

theorem on_board (hF : Admissible n F) (hs : S ⊆ crookedMembers F) :
    ∀ A ∈ S, A ⊆ Icc 1 n := by
  classical
  exact fun A ha z hz => mem_Icc.mpr (hF.1.1.1 A ((hs.trans (filter_subset _ _)) ha) z hz)

theorem omitter_contact (hF : Admissible n F) (hs : S ⊆ crookedMembers F)
    (hu : ∀ A ∈ S, A ⊆ U) (hx : x ∈ U) (hr : ∀ A ∈ S, x ∈ A)
    (hb : B ∈ F) (hxb : x ∉ B) :
    S.card + (B ∩ U).card.choose 2 ≤ (B ∩ U).card * (U.card - 2) := by
  classical
  refine first_contact hF hs hu inter_subset_right hx (fun h => hxb (mem_inter.mp h).1) hr ?_
  intro A ha
  obtain ⟨z,hz⟩ := admissible_members_meet hF ((hs.trans (filter_subset _ _)) ha) hb
  obtain ⟨ha',hb'⟩ := mem_inter.mp hz
  exact ⟨z,mem_inter.mpr ⟨ha',mem_inter.mpr ⟨hb',hu A ha ha'⟩⟩⟩

theorem rooted_contact (hF : Admissible n F) (hx : x ∈ Icc 1 n)
    (hb : B ∈ F) (hxb : x ∉ B) :
    (rootedMembers (crookedMembers F) x).card + B.card.choose 2 ≤ B.card * (n-2) := by
  have hs : rootedMembers (crookedMembers F) x ⊆ crookedMembers F := filter_subset _ _
  have h := omitter_contact hF hs (on_board hF hs) hx (fun _ ha => (mem_filter.mp ha).2) hb hxb
  have sub : B ⊆ Icc 1 n := fun z hz => mem_Icc.mpr (hF.1.1.1 B hb z hz)
  rwa [inter_eq_left.mpr sub,Nat.card_Icc,Nat.add_sub_cancel] at h

theorem many_short_sharp {P T Y : Finset (Finset ℕ)} (hn : 4 ≤ n)
    (hx : x ∈ Icc 1 n) (hF : Admissible n F)
    (ht : n-1 < P.card + T.card)
    (hP : ∀ A ∈ P, A ∈ F ∧ x ∈ A ∧ A.card = 2)
    (hT : ∀ A ∈ T, A ∈ F ∧ x ∈ A ∧ A.card = 3)
    (hY : Y ⊆ crookedMembers F) (ha : ∀ D ∈ Y, x ∉ D) :
    P.card + Y.card ≤ 3*n-5 := by
  have h := many_short_cost (cost := 6*(n-2)) (by omega) hx hF ht hP hT hY ha
    (fun {_ _ _} hs he hp => Nat.mul_le_mul_left 6 (by
      have h := jain_pair hF hs he hp (on_board hF hs)
      rwa [Nat.card_Icc,Nat.add_sub_cancel] at h)) (by omega)
  omega

#print axioms rooted_contact
#print axioms many_short_sharp
end Erdos272.Nonstarred.Cutoff820.AllOrders

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset

def contactBudget (b t : ℕ) := t * (b-2) - t.choose 2

theorem enlarge_contacts {a b t k : ℕ} (h : k + a.choose 2 ≤ a * (b-2))
    (ha : a ≤ t) (ht : t < b) : k ≤ contactBudget b t := by
  suffices k + t.choose 2 ≤ t * (b-2) by unfold contactBudget; omega
  induction t, ha using Nat.le_induction with
  | base => exact h
  | succ i _ ih =>
    have hh := ih (by omega)
    rw [Nat.choose_succ_succ' i 1,Nat.choose_one_right,Nat.add_mul,one_mul]
    rw [show (1:ℕ)+1 = 2 from rfl]
    omega

variable {n x y s r : ℕ} {F : Finset (Finset ℕ)} {B C : Finset ℕ}

/-- Either a pair row, or two triples with a common pair. The latter case
leaves a class forced through both distinct third sites. -/
theorem two_sites (hF : Admissible n F) (hx : x ∈ Icc 1 n) (hy : y ∈ Icc 1 n)
    (hxy : x ≠ y) (hb : B ∈ F) (hxb : x ∉ B) (hs : B.card ≤ s) (hsn : s < n)
    (hc : C ∈ F) (hyc : y ∉ C) (hr : C.card ≤ r) (hrn : r < n-1)
    (hcase : ({x,y} : Finset ℕ) ∈ F ∨
      ∃ z w, z ≠ w ∧ ({x,y,z} : Finset ℕ) ∈ F ∧ ({x,y,w} : Finset ℕ) ∈ F) :
    (crookedMembers F).card ≤ contactBudget n s + contactBudget (n-1) r +
      (if ({x,y} : Finset ℕ) ∈ F then 0 else n-4) := by
  classical
  let X := rootedMembers (crookedMembers F) x
  let R := crookedMembers F \ X
  let Y := rootedMembers R y
  let Z := R \ Y
  let U := (Icc 1 n).erase x
  have hX : X ⊆ crookedMembers F := filter_subset _ _
  have hR : R ⊆ crookedMembers F := sdiff_subset
  have hY : Y ⊆ R := filter_subset _ _
  have hZ : Z ⊆ R := sdiff_subset
  have nox (A) (ha : A ∈ R) : x ∉ A :=
    fun e => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨hR ha,e⟩)
  have noy (A) (ha : A ∈ Z) : y ∉ A :=
    fun e => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨hZ ha,e⟩)
  have hu (A) (ha : A ∈ R) : A ⊆ U := fun z hz =>
    mem_erase.mpr ⟨fun e => nox A ha (e ▸ hz),on_board hF hR A ha hz⟩
  have hyu : y ∈ U := mem_erase.mpr ⟨hxy.symm,hy⟩
  have hsize : U.card = n-1 := by
    unfold U
    rw [card_erase_of_mem hx,Nat.card_Icc,Nat.add_sub_cancel]
  have a : X.card ≤ contactBudget n s :=
    enlarge_contacts (rooted_contact hF hx hb hxb) hs hsn
  have b := omitter_contact hF (hY.trans hR) (fun A ha => hu A (hY ha)) hyu
    (fun _ ha => (mem_filter.mp ha).2) hc hyc
  rw [hsize] at b
  have b' := enlarge_contacts b ((card_le_card inter_subset_left).trans hr) hrn
  have hf : Z ⊆ F := (hZ.trans hR).trans (filter_subset _ _)
  have e₁ : R.card + X.card = (crookedMembers F).card := card_sdiff_add_card_eq_card hX
  have e₂ : Z.card + Y.card = R.card := card_sdiff_add_card_eq_card hY
  split
  next hp =>
      have he : Z = ∅ := eq_empty_iff_forall_not_mem.mpr fun A ha => by
        obtain ⟨z,hz⟩ := admissible_members_meet hF (hf ha) hp
        simp only [mem_inter,mem_insert,mem_singleton] at hz
        rcases hz with ⟨h,rfl|rfl⟩
        · exact nox A (hZ ha) h
        · exact noy A ha h
      rw [he,card_empty] at e₂
      omega
  next hp =>
      obtain ⟨z,w,hzw,hz,hw⟩ := hcase.resolve_left hp
      have forced (t) (ht : ({x,y,t} : Finset ℕ) ∈ F) (A) (ha : A ∈ Z) : t ∈ A := by
        obtain ⟨u,hu'⟩ := admissible_members_meet hF (hf ha) ht
        simp only [mem_inter,mem_insert,mem_singleton] at hu'
        rcases hu' with ⟨h,rfl|rfl|rfl⟩
        · exact (nox A (hZ ha) h).elim
        · exact (noy A ha h).elim
        · exact h
      have c := jain_pair (U := U.erase y) hF (hZ.trans hR) hzw
        (fun A ha => ⟨forced z hz A ha,forced w hw A ha⟩)
        (fun A ha u h => mem_erase.mpr ⟨fun e => noy A ha (e ▸ h),hu A (hZ ha) h⟩)
      rw [card_erase_of_mem hyu,hsize] at c
      omega

#print axioms two_sites
end Erdos272.Nonstarred.Cutoff820.AllOrders
