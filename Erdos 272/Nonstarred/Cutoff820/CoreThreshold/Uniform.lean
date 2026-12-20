import Nonstarred.Cutoff820.CoreThreshold.Late

namespace Erdos272.Nonstarred.Cutoff820
open Finset

def uniformCap (n : ℕ) := fourPairCap n+1

private theorem upper_budget {n b : ℕ} (hn : 886 ≤ n) (hb : b ≤ 58) :
    5670*b*n+1000*(4*contactPrice n) ≤ coreAllowance n*n+6000*3709 := by
  unfold contactPrice
  split
  · rename_i hh
    have hbase : 341166 ≤ coreAllowance n := by
      unfold coreAllowance
      rw [if_pos (by omega : n < 1350)]
      exact le_trans (by omega) (le_max_right _ _)
    linarith only [Nat.mul_le_mul_right n hb,Nat.mul_le_mul_right n hbase,hh]
  · rename_i hu
    have hn' : 901 ≤ n := by omega
    unfold coreAllowance
    split
    · have hm := Nat.mul_le_mul_right n (le_max_right 327500 (501*n-102720))
      have hs := congrArg (fun k => k*n) (Nat.sub_add_cancel (show 102720 ≤ 501*n by omega))
      have ht : 1802*n ≤ n*n+901*901 := by linarith only [two_mul_le_add_sq n 901]
      linarith only [Nat.mul_le_mul_right n hb,hm,hs,ht,hn']
    · have hd : 5670*b+44000 ≤ 433*n-27600 := by omega
      linarith only [Nat.mul_le_mul_right n hd]

theorem four_contact_uniform {n k c r : ℕ} {F : Finset (Finset ℕ)}
    {W B H : Finset ℕ} (hn : 820 ≤ n) (hF : Admissible n F)
    (hk : 2 ≤ k) (hH : shortCore n F k = H) (hc : c ∈ H)
    (hw : W ∈ F) (hs : W.card ≤ k) (hr : shortCore n F r = {c})
    (hB : B ∈ F) (hcB : c ∉ B)
    (hq : (H.card-1)*(r-1)+(W.card-H.card)*(k-H.card) ≤ 4)
    (hb : B.card ≤ uniformCap n) :
    F.card ≤ n.choose 2+1 := by
  unfold uniformCap fourPairCap at hb
  by_cases hh : n < 886
  · rw [if_pos hh] at hb
    exact four_contact_window hn hh hF hk hH hc hw hs hr hB hcB hq hb
  rw [if_neg hh] at hb
  have hc' := mem_shortCore.mp (show c ∈ shortCore n F k by rwa [hH])
  have hp : ∀ A ∈ F, A.card = 2 → c ∈ A := fun A ha e => hc'.2 A ha (by omega)
  have hy Y hY ha := (contact_at_cost (cost := contactPrice n) hF
    (fun {x y S} h hxy hf => by
      unfold contactPrice
      split
      · exact strict_pair_cost (by assumption) hF h hxy hf
      · exact crooked_fixed_pair_scaled hn hF h hxy hf)
    hH hc hw hs hr Y hY ha).trans (Nat.mul_le_mul_right _ hq)
  by_contra! hlarge
  have hroot : ∀ A ∈ F, A.card < 58 → c ∈ A := by
    intro A hA h
    apply Classical.byContradiction
    intro hca
    apply not_le_of_gt hlarge
    refine five_contact_exclusion hn hF hk hH hc hw hs hr hA hca hq (by decide) ?_
    rw [fourPairCap,if_neg hh]
    omega
  apply not_le_of_gt hlarge
  refine weighted_count_at_cost hn hF hc'.1 hp hB hcB (by omega) hy ?_
    (upper_budget (by omega) hb)
  intro P hP ha
  by_cases hmid : 150 < c ∧ c ≤ n-150
  · refine staircase_loss (q := 4) hn hF hlarge (by decide) hmid
      (fun A hA h => hroot A hA (by omega)) ?_ hP ha
    have hlim : contactPrice n ≤ 11*n := by unfold contactPrice; split <;> omega
    exact fun Y hY h => (hy Y hY h).trans (Nat.mul_le_mul_left 4 hlim)
  · have ht := edge_loss_58 hn hF (by omega) hroot hP ha
    omega

theorem singleton_three_58 {n c : ℕ} {F : Finset (Finset ℕ)} {B : Finset ℕ}
    (hn : 820 ≤ n) (hF : Admissible n F) (hcore : shortCore n F 3 = {c})
    (hB : B ∈ F) (hcB : c ∉ B) (hb : B.card ≤ uniformCap n) :
    F.card ≤ n.choose 2+1 := by
  obtain ⟨W,hw,hs⟩ := exists_small_row_at_first_contact (n := n) (F := F)
    (r := 3) (by omega) (by simp [hcore])
  refine four_contact_uniform hn hF (by decide : 2 ≤ 3)
    hcore (mem_singleton_self c) hw hs hcore hB hcB ?_ hb
  rw [card_singleton]
  omega

theorem shared_three_four {n c : ℕ} {F : Finset (Finset ℕ)} {B : Finset ℕ}
    (hn : 820 ≤ n) (hF : Admissible n F) (hh : (shortCore n F 3).card = 2)
    (hr : shortCore n F 4 = {c}) (hB : B ∈ F) (hcB : c ∉ B)
    (hb : B.card ≤ uniformCap n) :
    F.card ≤ n.choose 2+1 := by
  have hex : ∃ A ∈ F, A.card ≤ 3 := by
    by_contra! h
    have he : shortCore n F 3 = Icc 1 n := by
      ext x
      exact ⟨fun hx => (mem_shortCore.mp hx).1,fun hx =>
        mem_shortCore.mpr ⟨hx,fun A hA ha => (not_lt_of_ge ha (h A hA)).elim⟩⟩
    rw [he,Nat.card_Icc,Nat.add_sub_cancel] at hh
    omega
  obtain ⟨W,hw,hs⟩ := hex
  have hc := shortCore_antitone (by decide : 3 ≤ 4) (show c ∈ shortCore n F 4 by simp [hr])
  refine four_contact_uniform hn hF (by decide : 2 ≤ 3) rfl hc hw hs hr hB hcB ?_ hb
  rw [hh]
  omega

#print axioms four_contact_uniform
#print axioms singleton_three_58
#print axioms shared_three_four
end Erdos272.Nonstarred.Cutoff820
