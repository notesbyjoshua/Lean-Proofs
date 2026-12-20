import Nonstarred.Cutoff820.AllOrders.StockLengths
import Mathlib.Tactic.FieldSimp

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical
variable {n c Z s d : ℕ} {F S : Finset (Finset ℕ)} {odd : Bool}

theorem rooted_rectangle (hd : 0 < d)
    (hF : Admissible n F) (hSF : S ⊆ F)
    (hS : ∀ A ∈ S, c ∈ A ∧ APWithStep A d)
    (hp : ∀ A ∈ S, ∃ y ∈ A, c+Z ≤ y) :
    S.card ≤ ((c-1)/d+1)*((n-c-Z)/d+1) := by
  let cut := (Z+d-1)/d
  have hcut : Z ≤ cut*d := by
    have := Nat.mod_add_div (Z+d-1) d
    rw [mul_comm d] at this
    have := Nat.mod_lt (Z+d-1) hd
    unfold cut
    omega
  have rep (A : Finset ℕ) : ∃ a k i : ℕ, A ∈ S → i < k ∧ c = a+i*d ∧
      i ≤ (c-1)/d ∧ cut ≤ k-1-i ∧ k-1-i-cut ≤ (n-c-Z)/d ∧
      ∀ t, t ∈ A ↔ ∃ j < k, t = a+j*d := by
    by_cases ha : A ∈ S
    · obtain ⟨hc,a,k,hk,h⟩ := hS A ha
      obtain ⟨i,hi,he⟩ := (h _).mp hc
      have hl := (hF.1.1.1 _ (hSF ha) _ ((h _).mpr ⟨0,hk,rfl⟩)).1
      have hu := (hF.1.1.1 _ (hSF ha) _ ((h _).mpr ⟨k-1,by omega,rfl⟩)).2
      obtain ⟨y,hy,hy'⟩ := hp A ha
      obtain ⟨j,hj,hjy⟩ := (h _).mp hy
      have hm := Nat.mul_le_mul_right d (show j ≤ k-1 by omega)
      have h₁ : cut ≤ k-1-i := by
        apply Nat.le_of_lt_succ
        apply (Nat.div_lt_iff_lt_mul hd).mpr
        rw [Nat.succ_mul,Nat.sub_mul]
        omega
      refine ⟨a,k,i,fun _ => ⟨hi,he,(Nat.le_div_iff_mul_le hd).mpr (by omega),h₁,
        (Nat.le_div_iff_mul_le hd).mpr ?_,h⟩⟩
      rw [Nat.sub_mul,Nat.sub_mul]
      omega
    · exact ⟨0,0,0,fun h => (ha h).elim⟩
  choose a k i hr using rep
  rw [← card_range ((c-1)/d+1),← card_range ((n-c-Z)/d+1),← card_product]
  apply card_le_card_of_injOn (fun A => (i A,k A-1-i A-cut))
  · intro A ha
    obtain ⟨_,_,hl,_,hu,_⟩ := hr A ha
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hl),
      mem_range.mpr (Nat.lt_succ_of_le hu)⟩
  · intro A ha B hb eq
    obtain ⟨hi,he,_,hx,_,h⟩ := hr A ha
    obtain ⟨hj,hf,_,hy,_,g⟩ := hr B hb
    have e : i A = i B := congrArg Prod.fst eq
    have f : k A-1-i A-cut = k B-1-i B-cut := congrArg Prod.snd eq
    rw [e] at he
    have ha' : a A = a B := by omega
    have hk' : k A = k B := by omega
    ext x
    rw [h,g,ha',hk']

def pivotProduct (n c Z : ℕ) := (c-1)*(n-c-Z)
noncomputable def rootAllowance (n c Z d : ℕ) :=
  (↑(pivotProduct n c Z):ℝ)/(d:ℝ)^2 + (↑(n-1 : ℕ):ℝ)/d + 1

theorem rooted_real (hd : 0 < d) (hc : c ∈ Icc 1 n)
    (hF : Admissible n F) (hSF : S ⊆ F)
    (hS : ∀ A ∈ S, c ∈ A ∧ APWithStep A d)
    (hp : ∀ A ∈ S, ∃ y ∈ A, c+Z ≤ y) :
    (S.card:ℝ) ≤ rootAllowance n c Z d := by
  have h := (Nat.cast_le (α := ℝ)).mpr (rooted_rectangle hd hF hSF hS hp)
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_add,Nat.cast_one] at h
  have dl (m : ℕ) : (↑(m/d):ℝ) ≤ ↑m/(d:ℝ) := by
    apply (le_div_iff₀ (by exact_mod_cast hd : (0:ℝ) < d)).mpr
    exact_mod_cast Nat.div_mul_le_self m d
  have h₁ : (↑((c-1)/d : ℕ):ℝ) ≤ ↑(c-1 : ℕ)/(d:ℝ) := dl _
  have h₂ : (↑((n-c-Z)/d : ℕ):ℝ) ≤ ↑(n-c-Z : ℕ)/(d:ℝ) := dl _
  have h₃ : (↑(c-1 : ℕ):ℝ) + ↑(n-c-Z : ℕ) ≤ ↑(n-1 : ℕ) := by
    have := mem_Icc.mp hc
    exact_mod_cast (show c-1+(n-c-Z) ≤ n-1 by omega)
  have h₄ := h.trans (mul_le_mul (add_le_add h₁ (le_refl (1:ℝ)))
    (add_le_add h₂ (le_refl (1:ℝ))) (by positivity) (by positivity))
  apply h₄.trans
  unfold rootAllowance pivotProduct
  rw [Nat.cast_mul]
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have aux (a b : ℝ) :
      (a/d+1)*(b/d+1) = a*b/(d:ℝ)^2+(a+b)/d+1 := by
    field_simp
    ring
  rw [aux]
  exact add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right h₃ hd'.le)) le_rfl

#print axioms rooted_real
end Erdos272.Nonstarred.Cutoff820.AllOrders
