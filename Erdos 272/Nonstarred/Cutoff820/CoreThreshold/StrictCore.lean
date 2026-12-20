import Nonstarred.Cutoff820.CoreThreshold.Opposite
import Nonstarred.Cutoff820.CoreThreshold.StrictPair

namespace Erdos272.Nonstarred.Cutoff820
open Finset

def contactPrice (n : ℕ) := if n ≤ 900 then 6*(n+310) else 11*n

private theorem contact_price {n x y : ℕ} {F S : Finset (Finset ℕ)}
    (hn : 820 ≤ n) (hF : Admissible n F) (hS : S ⊆ crookedMembers F)
    (hxy : x ≠ y) (hpair : ∀ A ∈ S, x ∈ A ∧ y ∈ A) :
    6*S.card ≤ contactPrice n := by
  unfold contactPrice
  split
  · exact strict_pair_cost (by assumption) hF hS hxy hpair
  · exact crooked_fixed_pair_scaled hn hF hS hxy hpair

/-- The two endpoint inequalities suffice because the price below 901 is affine.
For the tail we use the quadratic lower bound on the available budget. -/
def fitsContacts (n b q loss : ℕ) : Prop :=
  (n ≤ 900 →
    (5670*b+6000*q)*820+1860000*q ≤ 327500*820+6000*loss ∧
    (5670*b+6000*q)*900+1860000*q ≤ 327500*900+6000*loss) ∧
  (900 < n → 3*(5670*b+11000*q) ≤ 3*348180+20*loss)

private theorem shifted_product {a b u v : ℕ} (hab : a ≤ b) (huv : u ≤ v) :
    a*v+b*u ≤ b*v+a*u := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le huv
  linarith only [Nat.mul_le_mul_right d hab]

private theorem price_budget {n b q loss : ℕ} (hn : 820 ≤ n) (hl : loss ≤ 2737)
    (hf : fitsContacts n b q loss) :
    5670*b*n+1000*(q*contactPrice n) ≤ coreAllowance n*n+6000*loss := by
  unfold contactPrice
  split
  · rename_i hu
    obtain ⟨h1,h2⟩ := hf.1 hu
    have hbase : 327500 ≤ coreAllowance n := by
      unfold coreAllowance
      rw [if_pos (by omega : n < 1350)]
      exact le_max_left _ _
    by_cases h : 5670*b+6000*q ≤ 327500
    · linarith only [Nat.mul_le_mul_right n hbase,shifted_product h hn,h1]
    · linarith only [Nat.mul_le_mul_right n hbase,shifted_product (le_of_not_ge h) hu,h2]
  · rename_i hu
    have hn' : 900 ≤ n := by omega
    have h := hf.2 (by omega)
    unfold coreAllowance
    split
    · have hb := Nat.mul_le_mul_right n (le_max_right 327500 (501*n-102720))
      have hsub := congrArg (fun k => k*n) (Nat.sub_add_cancel (show 102720 ≤ 501*n by omega))
      have ht : 1800*n ≤ n*n+900*900 := by linarith only [two_mul_le_add_sq n 900]
      have hprod : loss*n+2737*900 ≤ 2737*n+loss*900 := by
        exact shifted_product hl hn'
      linarith only [Nat.mul_le_mul_right n h,hb,hsub,ht,hprod,hn',Nat.zero_le loss]
    · have hd : 5670*b+11000*q ≤ 433*n-27600 := by omega
      linarith only [Nat.mul_le_mul_right n hd,Nat.zero_le loss]

theorem strict_contact_exclusion {n k c r q : ℕ} {F : Finset (Finset ℕ)}
    {W B H : Finset ℕ} (hn : 820 ≤ n) (hF : Admissible n F)
    (hk : 2 ≤ k) (hH : shortCore n F k = H) (hc : c ∈ H)
    (hw : W ∈ F) (hs : W.card ≤ k) (hr : shortCore n F r = {c})
    (hB : B ∈ F) (hcB : c ∉ B)
    (hq : (H.card-1)*(r-1)+(W.card-H.card)*(k-H.card) ≤ q) (hq9 : q ≤ 9)
    (hb : fitsContacts n B.card q 1952 ∨ (q ≤ 5 ∧ fitsContacts n B.card q 2737)) :
    F.card ≤ n.choose 2+1 := by
  refine exclusion_at_cost (cost := contactPrice n) hn hF hk hH hc hw hs hr hB hcB hq hq9
    (fun h => contact_price hn hF h) ?_ ?_
  · unfold fitsContacts at hb
    omega
  · rcases hb with h | ⟨h5,h⟩
    · exact Or.inl (price_budget hn (by decide) h)
    · exact Or.inr ⟨h5,price_budget hn le_rfl h⟩

theorem singleton_three_55 {n c : ℕ} {F : Finset (Finset ℕ)} {B : Finset ℕ}
    (hn : 820 ≤ n) (hF : Admissible n F) (hcore : shortCore n F 3 = {c})
    (hB : B ∈ F) (hcB : c ∉ B) (hb : B.card ≤ 55) :
    F.card ≤ n.choose 2+1 := by
  obtain ⟨W,hw,hs⟩ := exists_small_row_at_first_contact (n := n) (F := F)
    (r := 3) (by omega) (by simp [hcore])
  refine strict_contact_exclusion (q := 4) hn hF (by decide : 2 ≤ 3)
    hcore (mem_singleton_self c) hw hs hcore hB hcB ?_ (by decide)
    (Or.inr ⟨by decide,by unfold fitsContacts; omega⟩)
  rw [card_singleton]
  omega

theorem singleton_four_strict {n c : ℕ} {F : Finset (Finset ℕ)} {B : Finset ℕ}
    (hn : 820 ≤ n) (hF : Admissible n F) (hcore : shortCore n F 4 = {c})
    (hB : B ∈ F) (hcB : c ∉ B) (hb : B.card ≤ 46 ∨ (n ≤ 900 ∧ B.card ≤ 47)) :
    F.card ≤ n.choose 2+1 := by
  obtain ⟨W,hw,hs⟩ := exists_small_row_at_first_contact (n := n) (F := F)
    (r := 4) (by omega) (by simp [hcore])
  refine strict_contact_exclusion (q := 9) hn hF (by decide : 2 ≤ 4)
    hcore (mem_singleton_self c) hw hs hcore hB hcB ?_ (by decide)
    (Or.inl (by unfold fitsContacts; omega))
  rw [card_singleton]
  omega

theorem shared_three_strict {n c r : ℕ} {F : Finset (Finset ℕ)} {B : Finset ℕ}
    (hn : 820 ≤ n) (hF : Admissible n F) (h3 : 3 ≤ r)
    (hr : shortCore n F r = {c}) (hB : B ∈ F) (hcB : c ∉ B)
    (hb : ((shortCore n F 3).card = 2 ∧
      ((r ≤ 4 ∧ B.card ≤ 55) ∨ (r ≤ 5 ∧ B.card ≤ 53) ∨
       (r ≤ 6 ∧ B.card ≤ 51) ∨ (r ≤ 7 ∧ B.card ≤ 50) ∨
       (r ≤ 8 ∧ B.card ≤ 48) ∨ (r ≤ 9 ∧ (B.card ≤ 46 ∨ (n ≤ 900 ∧ B.card ≤ 47))))) ∨
      ((shortCore n F 3).card = 3 ∧ ((r ≤ 4 ∧ B.card ≤ 51) ∨ (r ≤ 5 ∧ B.card ≤ 48)))) :
    F.card ≤ n.choose 2+1 := by
  have hex : ∃ A ∈ F, A.card ≤ 3 := by
    by_contra! h
    have he : shortCore n F 3 = Icc 1 n := by
      ext x
      exact ⟨fun hx => (mem_shortCore.mp hx).1,fun hx =>
        mem_shortCore.mpr ⟨hx,fun A hA ha => (not_lt_of_ge ha (h A hA)).elim⟩⟩
    rw [he,Nat.card_Icc,Nat.add_sub_cancel] at hb
    omega
  obtain ⟨W,hw,hs⟩ := hex
  have hc := shortCore_antitone h3 (show c ∈ shortCore n F r by simp [hr])
  rcases hb with ⟨h2,hb⟩ | ⟨ht,hb⟩
  · refine strict_contact_exclusion (q := r) hn hF (by decide : 2 ≤ 3)
      rfl hc hw hs hr hB hcB ?_ (by omega) ?_
    · rw [h2]
      omega
    · unfold fitsContacts
      omega
  · refine strict_contact_exclusion (q := 2*(r-1)) hn hF (by decide : 2 ≤ 3)
      rfl hc hw hs hr hB hcB ?_ (by omega) ?_
    · rw [ht]
      omega
    · left
      unfold fitsContacts
      omega

#print axioms shared_three_strict
#print axioms singleton_four_strict
#print axioms strict_contact_exclusion
#print axioms singleton_three_55
end Erdos272.Nonstarred.Cutoff820
