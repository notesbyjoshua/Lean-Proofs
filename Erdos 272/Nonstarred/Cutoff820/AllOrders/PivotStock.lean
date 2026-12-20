import Nonstarred.Cutoff820.AllOrders.StockArea
import Nonstarred.RefinedTailLean.EndpointCount

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical
variable {n d s v L R c Z : ℕ} {S F : Finset (Finset ℕ)}

/-- A rectangle of actual progressions containing the same site. The
left and right capacities need not be symmetric. -/
theorem shared_rectangle (hs : 1 ≤ s) (hd : 0 < d)
    (hS : ∀ A ∈ S, v ∈ A ∧ s ≤ A.card ∧ APWithStep A d)
    (hboard : ∀ A ∈ S, ∀ x ∈ A, v ≤ x+L*d ∧ x ≤ v+R*d) :
    8*S.card + (2*(L+1)+1-2*s)^2 + (2*(R+1)+1-2*s)^2 ≤
      (2*(L+1+(R+1))+1-2*s)^2+1 := by
  have rep (A : Finset ℕ) : ∃ a k i : ℕ, A ∈ S → i < k ∧ v = a+i*d ∧
      s ≤ k ∧ ∀ t, t ∈ A ↔ ∃ j < k, t = a+j*d := by
    by_cases ha : A ∈ S
    · obtain ⟨hv,hk,a,k,_,h⟩ := hS A ha
      obtain ⟨i,hi,he⟩ := (h _).mp hv
      have e : A = (range k).image (fun j => a+j*d) := by
        ext t
        simp only [h,mem_image,mem_range]
        exact exists_congr fun _ => and_congr_right fun _ => eq_comm
      rw [e] at hk
      exact ⟨a,k,i,fun _ => ⟨hi,he,hk.trans (card_image_le.trans_eq (card_range k)),h⟩⟩
    · exact ⟨0,0,0,fun h => (ha h).elim⟩
  choose a k i hr using rep
  have hcard : S.card ≤ (lengthSlots (L+1) (R+1) s).card := by
    apply card_le_card_of_injOn (fun A => (i A,k A-1-i A))
    · intro A ha
      obtain ⟨hi,he,hk,h⟩ := hr A ha
      have hl := (hboard A ha _ ((h _).mpr ⟨0,by omega,rfl⟩)).1
      have hu := (hboard A ha _ ((h _).mpr ⟨k A-1,by omega,rfl⟩)).2
      have hl' : i A ≤ L := le_of_mul_le_mul_right (by omega : i A*d ≤ L*d) hd
      have hu' : k A-1-i A ≤ R := by
        apply le_of_mul_le_mul_right _ hd
        rw [Nat.sub_mul]
        omega
      simp only [lengthSlots,mem_filter,mem_product,mem_range]
      omega
    · intro A ha B hb eq
      obtain ⟨hi,he,hk,h⟩ := hr A ha
      obtain ⟨hj,hf,hl,g⟩ := hr B hb
      have e : i A = i B := congrArg Prod.fst eq
      have f : k A-1-i A = k B-1-i B := congrArg Prod.snd eq
      rw [e] at he
      have ha' : a A = a B := by omega
      have hk' : k A = k B := by omega
      ext x
      rw [h,g,ha',hk']
  have := length_area (L+1) (R+1) s (by omega)
  omega

/-- At each pitch, take the largest start among rows of that pitch. -/
theorem shared_site (hF : Admissible n F) (hSF : S ⊆ F) (hn : S.Nonempty)
    (hd : 0 < d) (hS : ∀ A ∈ S, APWithStep A d) :
    ∃ v ∈ Icc 1 n, ∀ A ∈ S, v ∈ A := by
  have existsRep A : ∃ a k : ℕ, A ∈ S →
      0 < k ∧ ∀ x, x ∈ A ↔ ∃ i < k, x = a+i*d := by
    by_cases hA : A ∈ S
    · obtain ⟨a,k,hk,hr⟩ := hS A hA
      exact ⟨a,k,fun _ => ⟨hk,hr⟩⟩
    · exact ⟨0,0,fun h => (hA h).elim⟩
  choose a k hrep using existsRep
  obtain ⟨D,hD,hmax⟩ := exists_max_image S a hn
  let c := a D
  have hcD : c ∈ D := ((hrep D hD).2 _).mpr ⟨0,(hrep D hD).1,by simp [c]⟩
  have hc A (hA : A ∈ S) : c ∈ A := by
    by_cases he : A = D
    · exact he.symm ▸ hcD
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr (nonemptyAP_ne_empty
      (hF.1.1.2 A (hSF hA) D (hSF hD) he))
    obtain ⟨hxA,hxD⟩ := mem_inter.mp hx
    obtain ⟨i,hi,hxi⟩ := ((hrep A hA).2 _).mp hxA
    obtain ⟨j,_,hxj⟩ := ((hrep D hD).2 _).mp hxD
    have hle : a A ≤ c := hmax A hA
    have hji : j ≤ i := by
      by_contra! hj
      have hmul := Nat.mul_lt_mul_of_pos_right hj hd
      dsimp [c] at hle
      omega
    refine ((hrep A hA).2 _).mpr ⟨i-j,by omega,?_⟩
    rw [Nat.sub_mul]
    dsimp [c]
    omega
  exact ⟨c,mem_Icc.mpr (hF.1.1.1 _ (hSF hD) _ hcD),hc⟩

theorem balanced_rectangle (hn : 1 ≤ n) (hs : 1 ≤ s) (hd : 0 < d)
    (hF : Admissible n F) (hSF : S ⊆ F)
    (hS : ∀ A ∈ S, s ≤ A.card ∧ APWithStep A d) :
    ∃ i j, i+j ≤ (n-1)/d ∧
      8*S.card + (2*(i+1)+1-2*s)^2 + (2*(j+1)+1-2*s)^2 ≤
        (2*(i+1+(j+1))+1-2*s)^2+1 := by
  have hex : ∃ v ∈ Icc 1 n, ∀ A ∈ S, v ∈ A := by
    by_cases h : S.Nonempty
    · exact shared_site hF hSF h hd (fun A ha => (hS A ha).2)
    · exact ⟨1,mem_Icc.mpr ⟨le_rfl,hn⟩,fun A ha => (h ⟨A,ha⟩).elim⟩
  obtain ⟨v,hv,hmem⟩ := hex
  obtain ⟨hvl,hvr⟩ := mem_Icc.mp hv
  refine ⟨(v-1)/d,(n-v)/d,?_,shared_rectangle hs hd (fun A ha =>
    ⟨hmem A ha,hS A ha⟩) ?_⟩
  · apply (Nat.le_div_iff_mul_le hd).mpr
    rw [Nat.add_mul]
    have := Nat.div_mul_le_self (v-1) d
    have := Nat.div_mul_le_self (n-v) d
    omega
  · intro A ha x hx
    obtain ⟨_,a,k,_,h⟩ := hS A ha
    obtain ⟨i,_,hi⟩ := (h _).mp (hmem A ha)
    obtain ⟨j,_,hj⟩ := (h _).mp hx
    have := hF.1.1.1 _ (hSF ha) _ hx
    have h₁ : i-j ≤ (v-1)/d := (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.sub_mul]; omega)
    have h₂ : j-i ≤ (n-v)/d := (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.sub_mul]; omega)
    have ha₁ := Nat.mul_le_mul_right d h₁
    have ha₂ := Nat.mul_le_mul_right d h₂
    rw [Nat.sub_mul] at ha₁ ha₂
    omega

#print axioms balanced_rectangle
end Erdos272.Nonstarred.Cutoff820.AllOrders
