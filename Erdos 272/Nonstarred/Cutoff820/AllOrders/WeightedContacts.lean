import Nonstarred.Cutoff820.AllOrders.ContactSeries

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset

/-- Distance in the original board, including sites no longer retained. -/
def contactGap (x y : ℕ) := (x-y)+(y-x)

/-- The second copy is available only for strict half-span gaps. -/
def gapCopies (n : ℕ) :=
  (Ico 1 n ×ˢ Icc 0 1).filter (fun a => a.2 = 0 ∨ 2*a.1 < n)

private def taggedGap (n x y : ℕ) : ℕ × ℕ :=
  (contactGap x y, if (2*x ≤ n+1 ∧ y < x) ∨ (n+1 < 2*x ∧ x < y) then 1 else 0)

def gapPrice (n : ℕ) (f : ℕ → ℕ) (t v : ℕ) :=
  t*v + ∑ a ∈ gapCopies n, (f a.1 - v)

/-- A free threshold v encodes the sum of the t largest corrections.
No sorting or tie-breaking hypothesis is needed for an upper bound. -/
theorem gap_price {n t x : ℕ} {T : Finset ℕ} (f : ℕ → ℕ) (v : ℕ)
    (hx : x ∈ Icc 1 n) (ht : T ⊆ Icc 1 n) (ho : x ∉ T) (hl : T.card ≤ t) :
    ∑ y ∈ T, f (contactGap x y) ≤ gapPrice n f t v := by
  have h₀ := mem_Icc.mp hx
  have sub : T.image (taggedGap n x) ⊆ gapCopies n := by
    intro a ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
    have hy' := mem_Icc.mp (ht hy)
    have hne : x ≠ y := fun e => ho (e.symm ▸ hy)
    simp only [gapCopies,mem_filter,mem_product,mem_Ico,mem_Icc,taggedGap,contactGap]
    split <;> omega
  have hi : Set.InjOn (taggedGap n x) (↑T : Set ℕ) := by
    intro y hy z hz he
    have hxy : x ≠ y := fun e => ho (e.symm ▸ (show y ∈ T from hy))
    have hxz : x ≠ z := fun e => ho (e.symm ▸ (show z ∈ T from hz))
    simp only [taggedGap,Prod.mk.injEq,contactGap] at he
    rcases lt_or_gt_of_ne hxy with h|h <;> rcases lt_or_gt_of_ne hxz with k|k
    · have e := he.1
      rw [Nat.sub_eq_zero_of_le h.le, Nat.sub_eq_zero_of_le k.le,zero_add,zero_add] at e
      exact (Nat.sub_add_cancel h.le).symm.trans ((congrArg (· + x) e).trans (Nat.sub_add_cancel k.le))
    · have e := he.2
      rcases le_or_gt (2*x) (n+1) with a|a
      · simp [a,not_lt_of_ge a,h,k,not_lt_of_ge h.le,not_lt_of_ge k.le] at e
      · simp [a,not_le_of_gt a,h,k,not_lt_of_ge h.le,not_lt_of_ge k.le] at e
    · have e := he.2
      rcases le_or_gt (2*x) (n+1) with a|a
      · simp [a,not_lt_of_ge a,h,k,not_lt_of_ge h.le,not_lt_of_ge k.le] at e
      · simp [a,not_le_of_gt a,h,k,not_lt_of_ge h.le,not_lt_of_ge k.le] at e
    · have e := he.1
      rw [Nat.sub_eq_zero_of_le h.le, Nat.sub_eq_zero_of_le k.le,add_zero,add_zero] at e
      have h₁ := Nat.sub_add_cancel h.le
      have h₂ := Nat.sub_add_cancel k.le
      rw [e] at h₁
      exact Nat.add_left_cancel (h₁.trans h₂.symm)
  have hsum := sum_le_sum_of_subset (f := fun a : ℕ × ℕ => f a.1 - v) sub
  rw [sum_image hi] at hsum
  have hle : ∑ y ∈ T, f (contactGap x y) ≤ ∑ y ∈ T, (v + (f (contactGap x y) - v)) :=
    sum_le_sum fun _ _ => by omega
  rw [sum_add_distrib,sum_const,smul_eq_mul] at hle
  exact hle.trans (Nat.add_le_add (Nat.mul_le_mul_right v hl) hsum)

#print axioms gap_price

open scoped Classical
variable {F S : Finset (Finset ℕ)} {U B : Finset ℕ} {x n : ℕ}
  {w : Finset ℕ → ℕ} {f : ℕ → ℕ}

def PairPrice (F : Finset (Finset ℕ)) (w : Finset ℕ → ℕ) (f : ℕ → ℕ) :=
  ∀ {S : Finset (Finset ℕ)} {x y : ℕ} {U : Finset ℕ}, S ⊆ crookedMembers F →
    x ≠ y → (∀ A ∈ S, x ∈ A ∧ y ∈ A) → (∀ A ∈ S, A ⊆ U) →
    ∑ A ∈ S, w A ≤ U.card - 2 + f (contactGap x y)

theorem corrected_contact (hp : PairPrice F w f) (hs : S ⊆ crookedMembers F)
    (hu : ∀ A ∈ S, A ⊆ U) (hb : B ⊆ U) (hx : x ∈ U) (hxb : x ∉ B)
    (hr : ∀ A ∈ S, x ∈ A) (hm : ∀ A ∈ S, (A ∩ B).Nonempty) :
    (∑ A ∈ S, w A) + B.card.choose 2 ≤ B.card * (U.card - 2) + ∑ y ∈ B, f (contactGap x y) := by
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
    have h₁ := hp (ht.trans hs) hxy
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
    have hc := sum_sdiff ht (f := w)
    rw [sum_insert hy,card_insert_of_not_mem hy,Nat.choose_succ_succ' B.card 1,Nat.choose_one_right,Nat.add_mul,one_mul,he]
    rw [show (1:ℕ)+1 = 2 from rfl]
    omega

def correctedBudget (n : ℕ) (f v : ℕ → ℕ) (b t : ℕ) :=
  contactBudget b t + gapPrice n f t (v t)

theorem corrected_price (hF : Admissible n F) (hp : PairPrice F w f) (v : ℕ → ℕ) :
    ContactPrice F w (correctedBudget n f v) := by
  intro S U B x t hs hu hx hr hb ho hl ht
  rcases S.eq_empty_or_nonempty with h|⟨A,ha⟩
  · simp [h]
  have hx' := on_board hF hs A ha (hr A ha)
  have hne : x ∉ B ∩ U := fun h => ho (mem_inter.mp h).1
  have hT : B ∩ U ⊆ Icc 1 n := fun _ hz => mem_Icc.mpr (hF.1.1.1 _ hb _ (mem_inter.mp hz).1)
  have hg := gap_price f (v t) hx' hT hne hl
  have hc := corrected_contact hp hs hu inter_subset_right hx hne hr (by
    intro D hd
    obtain ⟨z,hz⟩ := admissible_members_meet hF (mem_filter.mp (hs hd)).1 hb
    obtain ⟨hz,hz'⟩ := mem_inter.mp hz
    exact ⟨z,mem_inter.mpr ⟨hz,mem_inter.mpr ⟨hz',hu D hd hz⟩⟩⟩)
  have hbase : (B ∩ U).card.choose 2 ≤ (B ∩ U).card * (U.card-2) := by
    have := omitter_contact hF hs hu hx hr hb ho
    omega
  have hh := enlarge_contacts (a := (B ∩ U).card) (b := U.card) (k := (∑ A ∈ S, w A) - gapPrice n f t (v t))
    (by omega) hl ht
  unfold correctedBudget
  omega

theorem corrected_total (hF : Admissible n F) (hp : PairPrice F w f) (v : ℕ → ℕ)
    {r s : ℕ} {K : Finset ℕ} (hr : (shortCore n F r).card ≤ 1)
    (he : shortCore n F s = ∅) (hs : s < n) (hn : 2*r ≤ n) (hk : K ∈ F) (hl : K.card ≤ r) :
    ∑ A ∈ crookedMembers F, w A ≤ contactTotal (correctedBudget n f v) n r s := by
  refine (ordered_contacts hF (corrected_price hF hp v) hr he hs hn hk hl).trans
    (Nat.add_le_add_left ?_ _)
  exact sum_le_sum_of_subset (range_mono (Nat.sub_le_sub_right hl 1))

/-- Positive-part correction in the bridge computation. The ranks use
the prime factors of the original gap, in increasing order. -/
def bridgeCorrection (j g : ℕ) :=
  ∑ b ∈ (Icc 2 g).filter (fun b => b ∣ g),
    let ρ := (g.primeFactors.filter (fun p => p < b.minFac)).card
    let η := (b.primeFactors.erase g.minFac).card
    j*(ρ+2*η) - b.totient

/-- The remaining weighted hypothesis only concerns a single pair. -/
theorem clipped_total {j r s : ℕ} {K : Finset ℕ} (hF : Admissible n F)
    (hp : PairPrice F (fun A => min j (deficit A)) (bridgeCorrection j))
    (v : ℕ → ℕ) (hr : (shortCore n F r).card ≤ 1)
    (he : shortCore n F s = ∅) (hs : s < n) (hn : 2*r ≤ n) (hk : K ∈ F) (hl : K.card ≤ r) :
    ∑ A ∈ crookedMembers F, min j (deficit A) ≤
      contactTotal (correctedBudget n (bridgeCorrection j) v) n r s :=
  corrected_total hF hp v hr he hs hn hk hl

#print axioms clipped_total
#print axioms corrected_contact
#print axioms corrected_price
#print axioms corrected_total
end Erdos272.Nonstarred.Cutoff820.AllOrders
