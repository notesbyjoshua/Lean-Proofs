import Nonstarred.Cutoff820.AllOrders.ColumnData
import Nonstarred.Cutoff820.AllOrders.ColumnTail
namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Primitive.Columns
open Finset First
variable {a b l r t money z : ℕ}

theorem hole_count (hr : r < b) :
    (slots a b (r+1)).card + holes a b r ≤ (a+1)*(b-r) := by
  by_cases h : r = 0
  · subst r
    let S := Icc 0 a ×ˢ Icc 1 b
    let T := S.filter (fun p => ¬ 3 ≤ p.1+p.2)
    have he : T = ((Icc 0 (min a 1)) ×ˢ Icc 1 (min b 2)).filter (fun p => ¬ 3 ≤ p.1+p.2) := by
      ext ⟨x,y⟩
      simp only [T,S,mem_filter,mem_product,mem_Icc,le_min_iff]
      omega
    have hT : T.card = holes a b 0 := by
      have aux (i j : ℕ) (hi : i ≤ 1) (hj : j ≤ 2) (hl : 1 ≤ j) :
          (((Icc 0 i) ×ˢ Icc 1 j).filter (fun p => ¬ 3 ≤ p.1+p.2)).card = holes i j 0 := by
        interval_cases i <;> interval_cases j <;> first | omega | decide
      rw [he,aux _ _ (by omega) (by omega) (by omega)]
      simp [holes,lt_min_iff]
    have h₁ : (slots a b 1).card + T.card = S.card := filter_card_add_filter_neg_card_eq_card _
    rw [hT,show S.card = (a+1)*b by simp [S,Nat.card_Icc]] at h₁
    exact h₁.le
  by_cases h' : r = 1
  · subst r
    exact slots_two a b hr
  have hs := slots_le a b (r+1)
  rw [show b+1-(r+1) = b-r by omega] at hs
  simpa only [holes,if_neg h,if_neg h',add_zero] using hs

/-- Enlarging the cut by t−r introduces at most this many new crossings.
The subtraction of the exceptional adjacent pair is retained on both sides. -/
theorem lost_growth (h : r ≤ t) (ht : t < b) (hb : b ≤ 449) :
    lost t b ≤ lost r b + (t-r)*(b-r) := by
  have sub : cop (Ioc 0 t) (Ioc t b) ⊆
      cop (Ioc 0 r) (Ioc r b) ∪ (Ioc r t ×ˢ Ioc r b) := by
    intro p hp
    obtain ⟨hp,hc⟩ := mem_filter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    have hy' : p.2 ∈ Ioc r b := mem_Ioc.mpr ⟨h.trans_lt (mem_Ioc.mp hy).1,(mem_Ioc.mp hy).2⟩
    rcases le_or_gt p.1 r with hl|hl
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hx).1,hl⟩,hy'⟩,hc⟩)
    · exact mem_union_right _ (mem_product.mpr
        ⟨mem_Ioc.mpr ⟨hl,(mem_Ioc.mp hx).2⟩,hy'⟩)
  have h₁ := (card_le_card sub).trans (card_union_le _ _)
  rw [card_product,Nat.card_Ioc,Nat.card_Ioc] at h₁
  rw [lost_eq ht.le hb,lost_eq (h.trans ht.le) hb]
  omega

private theorem jump_ok (h : r < t) (ht : t < b) (hb : b ≤ 449)
    (hle : t ≤ r + jump a b l r money) : used a b l t ≤ money := by
  have hc : used a b l r ≤ money := by
    by_contra! he
    simp only [jump,if_pos he] at hle
    omega
  let k := 100*(a+1)
  let d := l*(b-r)-k
  have hs : (t-r)*d ≤ money-used a b l r := by
    by_cases hd : d = 0
    · rw [hd,mul_zero]; exact Nat.zero_le _
    have eq : jump a b l r money = (money-used a b l r)/d :=
      by simp only [jump,if_neg (not_lt.mpr hc),d,k,if_neg hd]
    rw [eq] at hle
    exact (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp (by omega)
  have hg := Nat.mul_le_mul_left l (lost_growth h.le ht hb)
  rw [Nat.mul_add,← Nat.mul_assoc, Nat.mul_right_comm l (t-r) (b-r),Nat.mul_comm _ (t-r)] at hg
  have he : k*(b-r) = k*(b-t)+(t-r)*k := by
    rw [Nat.mul_comm (t-r),← Nat.mul_add,show b-t+(t-r) = b-r by omega]
  have he' := Nat.mul_le_mul_left (t-r) (show l*(b-r) ≤ d+k by unfold d; omega)
  rw [Nat.mul_add] at he'
  change k*(b-r) + l*lost r b ≤ money at hc
  change (t-r)*d ≤ money - (k*(b-r)+l*lost r b) at hs
  change k*(b-t) + l*lost t b ≤ money
  omega

theorem scan_ok (fuel : ℕ) (hs : scan a b l money fuel r = true)
    (h : r ≤ t) (ht : t < b) (hb : b ≤ 449) :
    used a b l t ≤ money + 100*holes a b t := by
  induction fuel generalizing r with
  | zero => rw [scan,decide_eq_true_eq] at hs; omega
  | succ i ih =>
    rw [scan,if_neg (by omega : ¬ b ≤ r),Bool.and_eq_true,decide_eq_true_eq] at hs
    rcases h.eq_or_lt with he|hl
    · exact he ▸ hs.1
    by_cases hh : t ≤ r+jump a b l r money
    · exact (jump_ok hl ht hb hh).trans (Nat.le_add_right _ _)
    exact ih hs.2 (by omega)

theorem small_column {p : ℕ → ℕ} (h : cell z l p (a+b) a = true)
    (hz : z*(a+b) ≤ 100*(r+1)) (hr : r < b) (hu : a+b ≤ 164) :
    100*(slots a b (r+1)).card ≤ l*fullPairs a b (r+1) + p (a+b) := by
  unfold cell at h
  simp only [Nat.add_sub_cancel_left] at h
  have h₁ := scan_ok _ h (by omega : (z*(a+b)-1)/100 ≤ r) hr (by omega)
  have h₂ := Nat.mul_le_mul_left l (balance (by omega : a ≤ 449) (by omega) hr)
  rw [Nat.mul_add] at h₂
  have h₃ := Nat.mul_le_mul_left 100 (hole_count (a := a) hr)
  rw [Nat.mul_add,← Nat.mul_assoc] at h₃
  unfold used at h₁
  omega

#print axioms small_column
end Erdos272.Nonstarred.Cutoff820.AllOrders.Primitive.Columns
