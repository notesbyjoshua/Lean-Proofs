import Nonstarred.Basic
import Mathlib.Data.Finset.Prod

namespace Erdos272.Nonstarred.Cutoff820

open Finset

/-- The indices of the two anchors, together with the length, fit in three slots of a nine-site board. -/
theorem short_ap_through_pair_bound {u v : ℕ} {S : Finset (Finset ℕ)}
    (huv : u < v) (hS : ∀ A ∈ S, u ∈ A ∧ v ∈ A ∧ NonemptyAP A ∧ A.card < 9) :
    S.card ≤ 84 := by
  classical
  have data A : ∃ a d i j : ℕ, A ∈ S →
      0 < d ∧ i < j ∧ j < A.card ∧ A.card < 9 ∧
      u = a+i*d ∧ v = a+j*d ∧ (∀ z, z ∈ A ↔ ∃ l < A.card, z = a+l*d) := by
    by_cases hA : A ∈ S
    · obtain ⟨hu,hv,⟨a,d,k,hd,hk,hrep⟩,hsize⟩ := hS A hA
      obtain ⟨i,hi,hu⟩ := (hrep u).mp hu
      obtain ⟨j,hj,hv⟩ := (hrep v).mp hv
      have hcard : A.card = k := by
        have he : (range k).image (fun x => a+x*d) = A := by
          ext z
          simp only [hrep,mem_image,mem_range]
          exact exists_congr (fun _ => and_congr_right (fun _ => eq_comm))
        rw [← he,card_image_of_injective,card_range]
        intro x y he
        exact (Nat.mul_left_inj hd.ne').mp (Nat.add_left_cancel he)
      have hij : i < j := by
        by_contra! hn
        have hle := Nat.mul_le_mul_right d hn
        omega
      exact ⟨a,d,i,j,fun _ => ⟨hd,hij,by omega,hsize,hu,hv,by simpa only [hcard] using hrep⟩⟩
    · exact ⟨0,0,0,0,fun h => (hA h).elim⟩
  choose a d i j h using data
  let slots := (range 9).powersetCard 3
  let code A : Finset ℕ := {i A,j A,A.card}
  have hcount : S.card ≤ slots.card := by
    apply card_le_card_of_injOn code
    · intro A hA
      obtain ⟨_,hij,hjk,hk,_,_,_⟩ := h A hA
      refine mem_powersetCard.mpr ⟨?_,?_⟩
      · intro z hz
        change z ∈ ({i A,j A,A.card} : Finset ℕ) at hz
        simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> exact mem_range.mpr (by omega)
      · change ({i A,j A,A.card} : Finset ℕ).card = 3
        rw [card_insert_of_not_mem (by simp [hij.ne,(hij.trans hjk).ne]),card_pair hjk.ne]
    · intro A hA B hB he
      obtain ⟨hda,hia,hja,_,hua,hva,hrepA⟩ := h A hA
      obtain ⟨hdb,hib,hjb,_,hub,hvb,hrepB⟩ := h B hB
      change ({i A,j A,A.card} : Finset ℕ) = {i B,j B,B.card} at he
      have hAB : ∀ z ∈ ({i A,j A,A.card} : Finset ℕ), z ≤ B.card := by
        intro z hz
        rw [he] at hz
        simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> omega
      have hBA : ∀ z ∈ ({i B,j B,B.card} : Finset ℕ), z ≤ A.card := by
        intro z hz
        rw [← he] at hz
        simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> omega
      have hk : A.card = B.card := le_antisymm (hAB _ (by simp)) (hBA _ (by simp))
      have hfirstAB : i B ≤ i A := by
        have hh : i A ∈ ({i B,j B,B.card} : Finset ℕ) := he ▸ (by simp)
        simp only [mem_insert,mem_singleton] at hh
        rcases hh with h | h | h <;> omega
      have hfirstBA : i A ≤ i B := by
        have hh : i B ∈ ({i A,j A,A.card} : Finset ℕ) := he.symm ▸ (by simp)
        simp only [mem_insert,mem_singleton] at hh
        rcases hh with h | h | h <;> omega
      have hi := le_antisymm hfirstBA hfirstAB
      have hj : j A = j B := by
        have hh : j A ∈ ({i B,j B,B.card} : Finset ℕ) := he ▸ (by simp)
        simp only [mem_insert,mem_singleton] at hh
        rcases hh with h | h | h <;> omega
      have hgapA : v-u = (j A-i A)*d A := by
        rw [hua,hva,Nat.add_sub_add_left,Nat.sub_mul]
      have hgapB : v-u = (j B-i B)*d B := by
        rw [hub,hvb,Nat.add_sub_add_left,Nat.sub_mul]
      rw [← hi,← hj] at hgapB
      have hd := (Nat.mul_right_inj (show j A-i A ≠ 0 by omega)).mp (hgapA.symm.trans hgapB)
      have ha : a A = a B := by rw [hi,hd] at hua; omega
      ext z
      rw [hrepA,hrepB,hk,ha,hd]
  exact hcount.trans_eq (by
    dsimp [slots]
    rw [card_powersetCard,card_range]
    decide)

theorem short_genuine_stock_for_large_exclusive_minima {u v : ℕ} {F S : Finset (Finset ℕ)}
    (huv : u < v) (hSF : S ⊆ F)
    (hminU : ∀ A ∈ F, u ∉ A → 9 ≤ A.card)
    (hminV : ∀ A ∈ F, v ∉ A → 9 ≤ A.card)
    (hS : ∀ A ∈ S, NonemptyAP A ∧ A.card < 9) : S.card ≤ 84 := by
  refine short_ap_through_pair_bound huv (S := S) ?_
  intro A hA
  obtain ⟨hap,hsize⟩ := hS A hA
  exact ⟨Classical.byContradiction (fun h => (not_lt_of_ge (hminU A (hSF hA) h)) hsize),
    Classical.byContradiction (fun h => (not_lt_of_ge (hminV A (hSF hA) h)) hsize),hap,hsize⟩

#print axioms short_ap_through_pair_bound
#print axioms short_genuine_stock_for_large_exclusive_minima

end Erdos272.Nonstarred.Cutoff820
