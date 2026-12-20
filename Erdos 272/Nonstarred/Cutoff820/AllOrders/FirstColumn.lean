import Nonstarred.Cutoff820.AllOrders.PitchData
import Nonstarred.Cutoff820.AllOrders.SlotCounts
namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Primitive.First
open Finset
set_option maxRecDepth 8192

theorem row_spec (a : ℕ) (ha : a ≤ 449) :
    get (data a) 0 = 0 ∧ get diag a = get (data a) a ∧
    (a = 0 ∨ cells a (data a) (data (a-1)) = true) ∧
    every (fun b => test a b (get diag a) (get diag b) (get (data a) b)) (449-a) = true := by
  have h := verified a ha
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

theorem table (a b : ℕ) (ha : a ≤ 449) (hb : b ≤ 449) :
    get (data a) b = (box a b).card := by
  induction a generalizing b with
  | zero =>
    rw [show data 0 = 0 by decide +kernel]
    simp [get,box,cop]
  | succ a ih =>
    obtain ⟨h₀,_,h,_⟩ := row_spec (a+1) ha
    have hc := h.resolve_left (Nat.succ_ne_zero _)
    induction b with
    | zero => rw [h₀]; simp [box,cop]
    | succ b ihb =>
      have e := every_ok _ _ hc b (by omega)
      rw [beq_iff_eq,Nat.add_sub_cancel,ih b (by omega) (by omega),
        ih (b+1) (by omega) hb,ihb (by omega)] at e
      have he := box_cell a b
      omega

theorem tested (a b : ℕ) (hs : 3 ≤ a+b) (hu : a+b ≤ 449) :
    let k := 100*(a+1)
    let B := 86*(pairs a b - apLoss a b) + price (a+b)
    100*((a+1)*(b+1)+fee a+fee b-6) ≤ B ∧
    (b < 2 ∨ k*(b-1)+86*(b-2) ≤ B+100) ∧
    (b < 3 ∨ (k+172)*(b-2)+(86*b-344-k)^2/344 ≤ B+86) := by
  have ha : a ≤ 449 := by omega
  have hb : b ≤ 449 := by omega
  have h := every_ok _ _ (row_spec a ha).2.2.2 b (by omega)
  rw [(row_spec a ha).2.1,(row_spec b hb).2.1,table a a ha ha,table b b hb hb,
    table a b ha hb] at h
  simp only [test,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := h.resolve_left (not_lt.mpr hs)
  exact ⟨h₁,h₂,h₃⟩

/-- Optimize the crossing rectangle after writing r = 2 + x. -/
theorem quadratic (k b r : ℕ) (hr : 2 ≤ r) (hb : r < b) :
    (k+86*r)*(b-r) ≤ (k+172)*(b-2)+(86*b-344-k)^2/344 := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨y,he⟩ := Nat.exists_eq_add_of_le hb.le
  subst b
  rw [Nat.add_sub_cancel_left,show 2+x+y-2 = x+y by omega]
  let t := 86*(2+x+y)-344-k
  have ht : 86*(2+x+y) ≤ t+344+k := by unfold t; omega
  have hsq : 344*x*t ≤ t^2+172^2*x^2 := by
    rcases le_total t (172*x) with h|h
    · obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le h
      nlinarith only [congrArg (fun v => v^2) hz,congrArg (fun v => t*v) hz,
        Nat.zero_le (z^2)]
    · obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le h
      rw [hz]
      nlinarith only [Nat.zero_le (z^2)]
  have hmod := Nat.mod_add_div (t^2) 344
  have hlt := Nat.mod_lt (t^2) (by decide : 0 < 344)
  change _ ≤ _ + t^2/344
  by_contra! h
  nlinarith only [hsq,hmod,hlt,Nat.mul_le_mul_left x ht,show _ + 1 ≤ _ from h]

theorem prefix_small (a b w : ℕ) (hs : 3 ≤ a+b) (hu : a+b ≤ 449) (hw : w ≤ b) :
    100*(slots a b w).card ≤ 86*fullPairs a b w + price (a+b) := by
  obtain ⟨h₁,h₂,h₃⟩ := tested a b hs hu
  have hc := cost_le a b w hw
  by_cases h : w ≤ 1
  · have hsub : slots a b w ⊆ slots a b 0 := by
      intro p hp
      obtain ⟨hp,hp'⟩ := mem_filter.mp hp
      obtain ⟨hx,hy⟩ := mem_product.mp hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,mem_Icc.mpr ⟨Nat.zero_le _,(mem_Icc.mp hy).2⟩⟩,hp'⟩
    have hl := card_le_card hsub
    rw [slots_zero a b hs] at hl
    unfold fee at h₁
    rw [show w-1 = 0 by omega,zero_mul] at hc
    omega
  by_cases he : w = 2
  · subst w
    have ht := slots_two a b hw
    rw [show 2-1 = (1 : ℕ) by decide,one_mul] at hc
    rw [mul_assoc] at h₂
    omega
  have ht := slots_le a b w
  have hm := quadratic (100*(a+1)) b (w-1) (by omega) (by omega)
  have hm' := Nat.mul_le_mul_left 100 ht
  rw [show b+1-w = b-(w-1) by omega,← mul_assoc] at hm'
  rw [add_mul,mul_assoc 86] at hm
  have hp := Nat.mul_pos (show 0 < w-1 by omega) (show 0 < b-(w-1) by omega)
  omega

#print axioms prefix_small
end Erdos272.Nonstarred.Cutoff820.AllOrders.Primitive.First
