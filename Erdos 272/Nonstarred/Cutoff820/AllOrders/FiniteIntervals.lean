import Nonstarred.Cutoff820.AllOrders.FiniteLabels
import Nonstarred.Cutoff820.AllOrders.FiniteFormula
import Nonstarred.Cutoff820.AllOrders.FinitePrices
import Nonstarred.Cutoff820.AllOrders.Occupation
import Nonstarred.Cutoff820.AllOrders.FewBudget

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

variable {n N p b j C W e : ℕ} {F E : Finset (Finset ℕ)}

theorem enlarge_board (hF : Admissible n F) (hn : n ≤ N) : Admissible N F := by
  refine ⟨⟨⟨?_,hF.1.1.2⟩,hF.1.2⟩,hF.2⟩
  intro A ha x hx
  obtain ⟨hl,hr⟩ := hF.1.1.1 A ha x hx
  exact ⟨hl,hr.trans hn⟩

def intrinsicCap (N p u : ℕ) :=
  min (N.choose 3 - (N-1)^2/4)
    ((12*N.choose 3 + (u+1)^3 + 12*u*N + 2*N - 12*u*p)/12)

theorem intrinsic_cap (hF : Admissible n F) (hn : n ≤ N)
    (hp : p ≤ (ordinaryRows F).card) (u : ℕ) :
    (∑ A ∈ crookedMembers F, (intrinsic A).card) ≤ intrinsicCap N p u := by
  have h := enlarge_board hF hn
  have sub : crookedMembers F ⊆ F := filter_subset _ _
  refine le_min (Nat.le_sub_of_add_le ?_) ((Nat.le_div_iff_mul_le (by decide : 0 < 12)).mpr ?_)
  · exact (Nat.add_le_add_right (Nat.le_add_right _ _) _).trans (family_stock h sub)
  apply Nat.le_sub_of_add_le
  rw [mul_comm _ 12]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left (12*u) hp) _).trans (occupied_estimate h sub u)

/-- The two updates at one price column. Each earlier low-count cap
may be retained, even if a later iteration has reduced the bound C. -/
theorem column_update (hn : 820 ≤ n) (hF : Admissible n F) (hN : n ≤ N)
    (hp : p ≤ (ordinaryRows F).card) (u : ℕ) (hb : 7 ≤ b) (hu : b ≤ 162)
    (hj : 1 ≤ j) (hj' : j ≤ 7) (he : E.card ≤ e)
    (hs : ∀ A ∈ crookedMembers F, A ∉ E → b ≤ A.card)
    (hw : (∑ A ∈ crookedMembers F, min j (deficit A)) ≤ W)
    (L : ℕ → ℕ) (hl : ∀ i ∈ Ico 1 j, lowCount F E i ≤ L i)
    (hc : (crookedMembers F).card ≤ C) (hpos : 0 < Fees.column b j) :
    (crookedMembers F).card ≤ min C
      (min ((W + (j-1)*e + ∑ i ∈ Ico 1 j, L i)/j)
        (e + (intrinsicCap N p u +
          ∑ i ∈ Ico 1 j, (Fees.column b (i+1)-Fees.column b i)*L i)/Fees.column b j)) := by
  have hd (A) (ha : A ∈ crookedMembers F) : 1 ≤ deficit A :=
    (fee_lower (mem_filter.mp ha).2 (le_refl 2) (row_min hF A (mem_filter.mp ha).1) j).1
  refine le_min hc (le_min ?_ ?_)
  · apply (Nat.le_div_iff_mul_le hj).mpr
    rw [mul_comm]
    have h := clipped_count (crookedMembers F) E deficit (fun A => min j (deficit A))
      id L 1 j W e monotone_id he hw (fun A ha _ => le_min hj (hd A ha))
      (fun A ha _ => ⟨hd A ha,by simp [min_comm]⟩) hl
    simpa using h
  have h := clipped_count (crookedMembers F) E deficit (fun A => (intrinsic A).card)
    (Fees.column b) L 0 j _ e (Fees.column_mono hb hu) he (intrinsic_cap hF hN hp u)
    (fun _ _ _ => Nat.zero_le _) (by
      intro A ha ho
      have hn' := card_le_card (on_board hF (Subset.refl (crookedMembers F)) A ha)
      rw [Nat.card_Icc,Nat.add_sub_cancel] at hn'
      obtain ⟨hd',hcost⟩ := full_price_row (by omega : 2 ≤ b) (hs A ha ho) hn'
        (mem_filter.mp ha).2 j
      exact ⟨hd',(Fees.table_price hn hb hu (le_min hd' hj)
        ((min_le_right _ _).trans hj')).trans hcost⟩) hl
  rw [Nat.sub_zero] at h
  rw [add_comm,← Nat.sub_le_iff_le_add,Nat.le_div_iff_mul_le hpos,mul_comm,Nat.mul_sub]
  omega

/-- Each entry gives a left endpoint for the ordinary count and a
crooked-row upper bound valid from that point. -/
def covers (goal G P : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | lo, [] => decide (P < lo)
  | lo, q::qs =>
    decide (q.1 ≤ lo ∧ G+q.2 ≤ goal) && covers goal G P (goal-(G+q.2)+1) qs

theorem covers_sound {goal G P lo : ℕ} {qs : List (ℕ × ℕ)}
    (h : covers goal G P lo qs = true) (hl : lo ≤ p) (hp : p ≤ P)
    (hc : ∀ q ∈ qs, q.1 ≤ p → C ≤ q.2) : p+G+C ≤ goal := by
  induction qs generalizing lo with
  | nil =>
    simp only [covers,decide_eq_true_eq] at h
    omega
  | cons q qs ih =>
    simp only [covers,Bool.and_eq_true,decide_eq_true_eq] at h
    have := hc q (by simp) (by omega)
    by_cases he : p ≤ goal-(G+q.2)
    · omega
    exact ih h.2 (by omega) (fun z hz => hc z (List.mem_cons_of_mem _ hz))

theorem interval_upper {lo P G : ℕ} {qs : List (ℕ × ℕ)}
    (hlo : lo ≤ n) (hfew : (shortRows F).card ≤ 1)
    (hp : (longOrdinary F 4).card ≤ P)
    (hg : ((nonunitRows F).filter fun A => 4 ≤ A.card).card ≤ G)
    (h : covers (lo.choose 2) G P 0 qs = true)
    (hc : ∀ q ∈ qs, q.1 ≤ (longOrdinary F 4).card → (crookedMembers F).card ≤ q.2) :
    F.card ≤ n.choose 2 + 1 := by
  let H := (nonunitRows F).filter fun A => 4 ≤ A.card
  have hs : F ⊆ (longOrdinary F 4 ∪ H) ∪ crookedMembers F ∪ shortRows F := by
    intro A ha
    by_cases hl : A.card ≤ 3
    · exact mem_union_right _ (mem_filter.mpr ⟨ha,hl⟩)
    by_cases he : NonemptyAP A
    · apply mem_union_left
      apply mem_union_left
      by_cases hi : A ∈ ordinaryRows F
      · exact mem_union_left _ (mem_filter.mpr ⟨hi,by omega⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨ha,by omega,he,hi⟩,by omega⟩)
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ha,he⟩))
  have he := covers_sound h (Nat.zero_le _) hp hc
  have hH : H.card ≤ G := hg
  have hh := (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) hfew))
  have := Nat.choose_le_choose 2 hlo
  omega

#print axioms enlarge_board
#print axioms intrinsic_cap
#print axioms column_update
#print axioms covers_sound
#print axioms interval_upper
end Erdos272.Nonstarred.Cutoff820.AllOrders

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

/-- Restrict the multiplicity of one label to a chosen set of pitch
residues. A block of length k contributes k-t+1 consecutive starts.
These are disjoint between owners of the same label. -/
theorem finite_label_lines {n k d u x : ℕ} {F C : Finset (Finset ℕ)}
    (hF : Admissible n F) (hc : C ⊆ F) (hd : 0 < d) (ht : cliqueWidth d u ≤ k)
    (P : Finset ℕ → Finset ℕ) (a : Finset ℕ → ℕ)
    (hk : ∀ A ∈ C, CoreAt A (P A) d u)
    (hw : ∀ A ∈ C, block (a A) d k ⊆ P A)
    (hx : ∀ A ∈ C, x ∈ A \ P A)
    (R : Finset ℕ) (hr : ∀ A ∈ C, a A % d ∈ R) :
    let t := cliqueWidth d u
    C.card ≤ min (labelLimit n k d t)
      (R.card*((PitchPack.capacity n d-t+1)/(k-t+1))) := by
  intro t
  refine le_min (finite_label hF hc hd ht P a hk hw hx) ?_
  have ht' : 2 ≤ t := Nat.le_add_right _ _
  have tk : t ≤ k := ht
  let m := k-t+1
  let N := n-(t-1)*d
  let G := fun r => C.filter fun A => a A % d = r
  have sub : C ⊆ R.biUnion G := fun A ha =>
    mem_biUnion.mpr ⟨_,hr A ha,mem_filter.mpr ⟨ha,rfl⟩⟩
  refine (card_le_card sub).trans (PitchPack.union_budget ?_)
  intro r _
  rcases (G r).eq_empty_or_nonempty with he|hne
  · simp [he]
  have hm : 0 < m := by unfold m; omega
  let V := fun A => block (a A) d m
  have win (A) (ha : A ∈ C) (z) (hz : z ∈ V A) : block z d t ⊆ P A := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have := mem_range.mp hi
    unfold m at this
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have := mem_range.mp hj
    exact hw A ha (mem_image.mpr ⟨i+j,mem_range.mpr (by omega),by rw [Nat.add_mul,add_assoc]⟩)
  have dis : Set.PairwiseDisjoint (↑(G r) : Set (Finset ℕ)) V := by
    intro A ha B hb ne
    have ca := (mem_filter.mp ha).1
    have cb := (mem_filter.mp hb).1
    apply disjoint_left.mpr
    intro z h₁ h₂
    have h := (hk A ca).width_excludes (hk B cb).sub
      (hF.1.1.2 A (hc ca) B (hc cb) ne) (win A ca z h₁) (win B cb z h₂)
    exact disjoint_left.mp h (hx A ca) (mem_sdiff.mp (hx B cb)).1
  let U := (G r).biUnion V
  have card : U.card = (G r).card*m := by
    unfold U
    rw [card_biUnion dis]
    simp [V,block_card _ _ hd]
  have site (z) (hz : z ∈ U) : z ∈ Icc 1 N ∧ z % d = r := by
    obtain ⟨A,ha,hz⟩ := mem_biUnion.mp hz
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    have h := (win A ha z hz).trans (hk A ha).sub
    have h₁ := (hF.1.1.1 _ (hc ha) _ (h (mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩))).1
    have h₂ := (hF.1.1.1 _ (hc ha) _ (h (mem_image.mpr ⟨t-1,mem_range.mpr (by omega),rfl⟩))).2
    simp only [zero_mul,add_zero] at h₁
    refine ⟨mem_Icc.mpr ⟨h₁,by unfold N; omega⟩,?_⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    simpa using he
  have hu := PitchPack.residue_bound (U := U) (n := N) (d := d)
    (fun z hz => (site z hz).1)
    (fun x hx y hy => (site x hx).2.trans (site y hy).2.symm)
  have hp : U.Nonempty := card_pos.mp (by rw [card]; exact Nat.mul_pos (card_pos.mpr hne) hm)
  obtain ⟨z,hz⟩ := hp
  have hn := mem_Icc.mp (site z hz).1
  have hh : (N-1)/d+(t-1) ≤ (n-1)/d := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [Nat.add_mul]
    have := Nat.div_mul_le_self (N-1) d
    unfold N at *
    omega
  apply (Nat.le_div_iff_mul_le hm).mpr
  rw [card] at hu
  unfold PitchPack.capacity at hu ⊢
  omega

#print axioms finite_label_lines
end Erdos272.Nonstarred.Cutoff820.AllOrders
