import Nonstarred.Cutoff820.AllOrders.ReferenceWindow
import Nonstarred.Cutoff820.AllOrders.BoxTerms

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Reference
open Finset

noncomputable def rootBox : Box := ⟨17*819/200,7*819/25,0,819,0,819⟩

noncomputable def firstTest (B : Box) (odd : Bool) :=
  firstExcess 819 B.b (upperX B) (upperA B 1 + ∑ d ∈ Icc 2 11,
    max (upperA B d) (upperS B odd d - upperX B/(d:ℝ)^2))

noncomputable def secondTest (B : Box) (odd : Bool) (t K : ℕ) :=
  secondExcess 819 B.l B.b (upperQ B)
    (∑ d ∈ Icc 2 11, max (upperA B d) (upperS B odd d))
    t K (if odd then ↑(100-2*t : ℕ) else 0)

/-- Both closed children must be certified. Even at a shared endpoint
the price used for the second test has to be available throughout. -/
inductive Certified (odd : Bool) : Box → Prop where
  | first (B : Box) (ha : 1 ≤ B.a) (hu : B.b ≤ 819)
      (test : firstTest B odd ≤ 0) : Certified odd B
  | second (B : Box) (ha : 1 ≤ B.a) (hu : B.b ≤ 819) (hl : 0 ≤ B.l)
      (z t K : ℕ) (hp : pitchAvailable 100 z t K) (hz : (z:ℝ)*819 ≤ 100*B.i)
      (test : secondTest B odd t K ≤ 0) : Certified odd B
  | infeasible (B : Box) (he : 819 < B.l+B.i) : Certified odd B
  | lengthCut (B : Box) (m : ℝ) :
      Certified odd {B with b := m} → Certified odd {B with a := m} → Certified odd B
  | leftCut (B : Box) (m : ℝ) :
      Certified odd {B with r := m} → Certified odd {B with l := m} → Certified odd B
  | pivotCut (B : Box) (m : ℝ) :
      Certified odd {B with j := m} → Certified odd {B with i := m} → Certified odd B

theorem certified_sound {L Z s : ℝ} {odd : Bool} (hl : 0 ≤ L) (hz : 0 ≤ Z)
    (hb : L+Z ≤ 819) {B : Box} (cert : Certified odd B) (hc : Covers B L Z s) :
    ¬ ReferencePossible L Z s odd := by
  intro h
  induction cert with
  | first B ha hu test =>
    exact (not_lt_of_ge test) (h.1.trans_le (first_box hl hz hb ha hc hu odd))
  | second B ha hu h₀ z t K hp hi test =>
    have he := h.2 z t K hp (hi.trans (by linarith only [hc.2.2.2.2.1]))
    have hv : (0:ℝ) ≤ (if odd then ↑(100-2*t : ℕ) else 0) := by split <;> positivity
    exact (not_lt_of_ge test) (he.trans_le
      (second_box hz hb ha hc h₀ hu odd (Nat.cast_nonneg t) hv K))
  | infeasible B he => linarith only [hb,he,hc.2.2.1,hc.2.2.2.2.1]
  | lengthCut B m _ _ left right =>
    rcases le_total s m with h|h
    · exact left ⟨hc.1,h,hc.2.2⟩
    · exact right ⟨h,hc.2⟩
  | leftCut B m _ _ left right =>
    obtain ⟨a,b,l,r,i,j⟩ := hc
    rcases le_total L m with h|h
    · exact left ⟨a,b,l,h,i,j⟩
    · exact right ⟨a,b,h,r,i,j⟩
  | pivotCut B m _ _ left right =>
    obtain ⟨a,b,l,r,i,j⟩ := hc
    rcases le_total Z m with h|h
    · exact left ⟨a,b,l,r,i,h⟩
    · exact right ⟨a,b,l,r,h,j⟩

theorem dense_upper_of_coverage (cert : ∀ odd, Certified odd rootBox)
    {n : ℕ} {F : Finset (Finset ℕ)} (hn : 820 ≤ n) (hF : Admissible n F)
    (hd : n-1 < (shortRows F).card) : F.card ≤ n.choose 2 + 1 := by
  by_contra! hbig
  obtain ⟨odd,L,Z,s,hl,hz,hb,ha,hu,h⟩ := dense_reference hn hF hbig hd
  refine certified_sound hl hz hb (cert odd) ?_ h
  unfold Covers rootBox
  dsimp only
  exact ⟨by linarith,by linarith,hl,by linarith,hz,by linarith⟩

#print axioms certified_sound
#print axioms dense_upper_of_coverage
end Erdos272.Nonstarred.Cutoff820.AllOrders.Reference
