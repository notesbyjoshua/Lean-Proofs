import Nonstarred.Cutoff820.AllOrders.BridgeTests
import Nonstarred.Cutoff820.AllOrders.NormalizedChecks
import Nonstarred.Cutoff820.AllOrders.NormalizedColumns

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset

theorem gap_price_eval (n t v : ℕ) (f : ℕ → ℕ) :
    gapPrice n f t v =
      t*v + ∑ g ∈ Ico 1 n, (f g-v)*(if 2*g < n then 2 else 1) := by
  have e : Icc 0 1 = ({0,1} : Finset ℕ) := by
    ext a
    simp only [mem_Icc,mem_insert,mem_singleton]
    omega
  rw [gapPrice,gapCopies,sum_filter,sum_product,e]
  congr 1
  apply sum_congr rfl
  intro g _
  by_cases h : 2*g < n <;> simp [h,mul_two]
  omega

namespace Normalized
variable {l n N k t i j r s A B m R : ℕ}

/-- Rational monotonicity after clearing denominators. This version
keeps the entire correction on the positive side. -/
theorem lower_endpoint {d E a b : ℕ} (hl : l ≤ n) (hd : 2*d ≤ k*l)
    (ha : a+d = k*n+E) (hb : b+d = k*l+E) : a*l^2 ≤ b*n^2 := by
  have e : d*(l+n) ≤ k*l*n := by
    nlinarith only [Nat.mul_le_mul_left d hl,Nat.mul_le_mul_right n hd]
  have h : d*(l+n)*(n-l) ≤ k*l*n*(n-l) := Nat.mul_le_mul_right _ e
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hl
  subst n
  rw [Nat.add_sub_cancel_left] at h
  nlinarith only [h,congrArg (fun t => t*l^2) ha,congrArg (fun t => t*(l+z)^2) hb,
    Nat.mul_le_mul_left E (Nat.pow_le_pow_left (Nat.le_add_right l z) 2)]

theorem contact_identity (hl : 820 ≤ l) (hi : i ≤ 161) (hk : k ≤ 162) :
    contactBudget (l-i) k + (k*(i+2)+k.choose 2) = k*l ∧
    2*(k*(i+2)+k.choose 2) ≤ k*l := by
  have hm : k.choose 2 ≤ k*(l-i-2) := by
    rw [Nat.choose_two_right]
    have := Nat.mul_le_mul_left k (show k-1 ≤ l-i-2 by omega)
    omega
  have e := Nat.sub_add_cancel (show i+2 ≤ l by omega)
  rw [← Nat.sub_sub] at e
  have he := congrArg (fun t => k*t) e
  dsimp only at he
  rw [mul_add] at he
  constructor
  · unfold contactBudget
    omega
  rw [Nat.choose_two_right]
  have h := Nat.mul_le_mul_left k (show 2*(i+2)+(k-1) ≤ l by omega)
  nlinarith only [h, show 2*(k*(k-1)/2) ≤ k*(k-1) by omega]

theorem contact_lift {E e : ℕ} (hl : 820 ≤ l) (hn : l ≤ n)
    (hi : i ≤ 161) (ht : t ≤ k) (hk : k ≤ 162) (he : e ≤ E) :
    (contactBudget (n-i) t + e)*l^2 ≤ (contactBudget (l-i) k + E)*n^2 := by
  have ha := (contact_identity (hl.trans hn) hi hk).1
  have hb := contact_identity hl hi hk
  have hc := (contact_identity (hl.trans hn) hi (ht.trans hk)).1
  have hm : contactBudget (n-i) t ≤ contactBudget (n-i) k := by
    apply enlarge_contacts _ ht (by omega)
    have ht' := congrArg (fun a => t*a) (Nat.sub_add_cancel (show i+2 ≤ n by omega))
    dsimp only at ht'
    rw [← Nat.sub_sub,mul_add] at ht'
    omega
  apply le_trans (Nat.mul_le_mul_right (l^2) (Nat.add_le_add hm he))
  exact lower_endpoint (E := E) hn hb.2 (by omega) (by have := hb.1; omega)

theorem gap_lift {f g : ℕ → ℕ} (hn : n ≤ N) (ht : t ≤ k) (v : ℕ)
    (he : ∀ a ∈ Ico 1 n, f a ≤ g a) : gapPrice n f t v ≤ gapPrice N g k v := by
  unfold gapPrice
  refine Nat.add_le_add (Nat.mul_le_mul_right _ ht) (le_trans
    (sum_le_sum (s := gapCopies n) (g := fun a => g a.1-v) ?_)
    (sum_le_sum_of_subset ?_))
  · intro a ha
    exact Nat.sub_le_sub_right (he _ (mem_product.mp (mem_filter.mp ha).1).1) _
  intro a ha
  simp only [gapCopies,mem_filter,mem_product,mem_Ico,mem_Icc] at *
  omega

/-- The first slot can have B contacts. Each following slot has A-1.
R counts the following slots, and can be reduced when a short row exists. -/
def padded (l A B R : ℕ) (E : ℕ → ℕ) :=
  contactBudget l B + E B +
    ∑ i ∈ range R, (contactBudget (l-1-i) (A-1)+E (A-1))

theorem pad_lists {e E : ℕ → ℕ} (hl : 820 ≤ l) (hn : l ≤ n)
    (hr : r ≤ A) (hs : s ≤ B) (ha : A ≤ 162) (hb : B ≤ 162)
    (hm : m ≤ R) (hR : R ≤ 161) (h₁ : e s ≤ E B) (h₂ : e (r-1) ≤ E (A-1)) :
    padded n r s m e * l^2 ≤ padded l A B R E * n^2 := by
  unfold padded
  rw [add_mul _ _ (l^2),add_mul _ _ (n^2)]
  refine Nat.add_le_add ?_ ?_
  · simpa only [Nat.sub_zero] using contact_lift (i := 0) hl hn (by decide) hs hb h₁
  rw [sum_mul,sum_mul]
  apply le_trans _ (sum_le_sum_of_subset (range_mono hm))
  apply sum_le_sum
  intro a ha'
  have := mem_range.mp ha'
  simpa only [Nat.sub_sub,add_comm 1 a] using
    contact_lift (i := a+1) hl hn (by omega) (Nat.sub_le_sub_right hr 1) (by omega) h₂

theorem scale_lift {a b W : ℕ} (hl : 0 < l) (h : a*l^2 ≤ b*n^2)
    (hw : scale*b ≤ W*l^2) : scale*a ≤ W*n^2 := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < l^2 from Nat.pow_pos hl)
  calc
    _ = scale*(a*l^2) := by rw [mul_assoc]
    _ ≤ scale*(b*n^2) := Nat.mul_le_mul_left _ h
    _ = scale*b*n^2 := by rw [mul_assoc]
    _ ≤ W*l^2*n^2 := Nat.mul_le_mul_right _ hw
    _ = W*n^2*l^2 := by rw [mul_right_comm]

theorem padded_weight {v : ℕ → ℕ} {W : ℕ}
    (hl : 820 ≤ l) (hn : l ≤ n) (hN : n ≤ N)
    (hrs : r ≤ s) (hr0 : 1 ≤ r) (hr : r ≤ A) (hs : s ≤ B) (ha : A ≤ 162) (hb : B ≤ 162)
    (hm : m-1 ≤ R) (hR : R ≤ 161)
    (hw : scale*padded l A B R (fun t =>
      if j = 1 then 0 else gapPrice N (columnCorrection n j) t (v t)) ≤ W*l^2) :
    scale*weightBudget n r s m j (fun t => if t = s then v B else v (A-1)) ≤ W*n^2 := by
  apply scale_lift (by omega : 0 < l) _ hw
  by_cases hj : j = 1
  · simp only [weightBudget,hj,if_true]
    simpa only [padded,add_zero,contactSum] using
      pad_lists (e := fun _ => 0) (E := fun _ => 0) hl hn hr hs ha hb hm hR le_rfl le_rfl
  simp only [weightBudget,hj,if_false]
  have hne : r-1 ≠ s := by omega
  let e := fun t => gapPrice n (columnCorrection n j) t (if t = s then v B else v (A-1))
  apply pad_lists (e := e) hl hn hr hs ha hb hm hR
  · simp only [e,if_true]
    exact gap_lift hN hs _ (fun _ _ => le_rfl)
  · simp only [e,if_neg hne]
    exact gap_lift hN (Nat.sub_le_sub_right hr 1) _ (fun _ _ => le_rfl)

theorem first_eq (q : Box) :
    firstWeight q = padded q.l q.A q.B (q.A-1) (fun _ => 0) := by
  have he (n k : ℕ) : slot n k = contactBudget n k := by
    rw [slot,contactBudget,Nat.choose_two_right]
  have ht (a : ℕ) : tailSlots q.l (q.A-1) a =
      ∑ i ∈ range a, contactBudget (q.l-1-i) (q.A-1) := by
    induction a with
    | zero => simp [tailSlots]
    | succ a ih => rw [tailSlots,ih,sum_range_succ,he]
  simp only [firstWeight,padded,he,ht,add_zero]

theorem first_bound {q : Box} {W : ℕ} (hl : 820 ≤ q.l) (hi : q.inside n r s)
    (ha : q.A ≤ 162) (hb : q.B ≤ 162) (hw : scale*firstWeight q ≤ W*q.l^2) :
    scale*contactTotal contactBudget n r s ≤ W*n^2 := by
  rw [first_eq] at hw
  obtain ⟨hn,_,_,hr,_,hs⟩ := hi
  apply scale_lift (by omega : 0 < q.l) _ hw
  simpa only [padded,add_zero,contactSum,contactTotal] using
    pad_lists (e := fun _ => 0) (E := fun _ => 0) hl hn hr hs ha hb
      (Nat.sub_le_sub_right hr 1) (by omega) le_rfl le_rfl

theorem padded_growth (hl : 820 ≤ l) (hn : l ≤ n) (ha : A ≤ 162)
    (hb : B ≤ 162) (E : ℕ → ℕ) :
    padded n A B (A-1) E =
      padded l A B (A-1) E + (n-l)*(B+(A-1)*(A-1)) := by
  have h (i k : ℕ) (hi : i ≤ 161) (hk : k ≤ 162) :
      contactBudget (n-i) k + E k = contactBudget (l-i) k + E k + (n-l)*k := by
    have h₁ := (contact_identity hl hi hk).1
    have h₂ := (contact_identity (hl.trans hn) hi hk).1
    nlinarith only [h₁,h₂,congrArg (fun t => k*t) (Nat.sub_add_cancel hn)]
  have h₁ := h 0 B (by decide) hb
  simp only [Nat.sub_zero] at h₁
  have h₂ : (∑ i ∈ range (A-1), (contactBudget (n-1-i) (A-1)+E (A-1))) =
      ∑ i ∈ range (A-1), (contactBudget (l-1-i) (A-1)+E (A-1)+(n-l)*(A-1)) := by
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    simpa only [Nat.sub_sub] using h (1+i) (A-1) (by omega) (by omega)
  rw [padded,padded,h₁,h₂,sum_add_distrib,sum_const,card_range,smul_eq_mul]
  ring

end Normalized
end Erdos272.Nonstarred.Cutoff820.AllOrders
