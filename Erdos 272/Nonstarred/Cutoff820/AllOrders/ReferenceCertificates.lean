import Nonstarred.Cutoff820.AllOrders.BoxCover
import Nonstarred.Cutoff820.AllOrders.GridBounds
import Nonstarred.Cutoff820.AllOrders.GridData

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Reference
namespace Grid

set_option maxHeartbeats 900000 in
theorem price {z t K : ℕ} (h : menu z t K = true) : pitchAvailable 100 z t K := by
  unfold menu at h
  have hh := of_decide_eq_true h
  unfold pitchAvailable
  rcases hh with h|h|h|h|h|h|h|h|h <;> omega

theorem check_sound (odd : Bool) (tree : Tree) (C : Cell)
    (h : check odd tree C = true) : Certified odd (box C) := by
  induction tree generalizing C with
  | f =>
    rw [check,Bool.and_eq_true] at h
    obtain ⟨hv,hf⟩ := h
    unfold valid at hv
    obtain ⟨ha,hu,hl⟩ := of_decide_eq_true hv
    obtain ⟨h₁,h₂,_⟩ := box_limits ha hu
    exact .first _ h₁ h₂ (first_bound ha hl hf)
  | s z t K =>
    rw [check,Bool.and_eq_true,Bool.and_eq_true] at h
    obtain ⟨⟨hv,hm⟩,hs⟩ := h
    unfold valid at hv
    obtain ⟨ha,hu,hl⟩ := of_decide_eq_true hv
    obtain ⟨h₁,h₂,h₃⟩ := box_limits ha hu
    obtain ⟨hz,hb⟩ := second_bound ha hu hl hs
    exact .second _ h₁ h₂ h₃ z t K (price hm) hz hb
  | len m u v ih jh =>
    rw [check,Bool.and_eq_true] at h
    exact .lengthCut _ (unitVal m) (ih _ h.1) (jh _ h.2)
  | left m u v ih jh =>
    rw [check,Bool.and_eq_true] at h
    exact .leftCut _ (unitVal m) (ih _ h.1) (jh _ h.2)
  | pivot m u v ih jh =>
    rw [check,Bool.and_eq_true] at h
    exact .pivotCut _ (unitVal m) (ih _ h.1) (jh _ h.2)

theorem initial_eq : box initial = rootBox := by
  norm_num [box,initial,rootBox,unitVal,N,q,Q]

end Grid

theorem reference_coverage : ∀ odd : Bool, Certified odd rootBox := by
  intro odd
  rw [← Grid.initial_eq]
  cases odd with
  | false => exact Grid.check_sound _ _ _ Grid.pass_false
  | true => exact Grid.check_sound _ _ _ Grid.pass_true

theorem dense_upper {n : ℕ} {F : Finset (Finset ℕ)} (hn : 820 ≤ n)
    (hF : Admissible n F) (hd : n-1 < (shortRows F).card) :
    F.card ≤ n.choose 2 + 1 :=
  dense_upper_of_coverage reference_coverage hn hF hd

#print axioms Grid.check_sound
#print axioms reference_coverage
#print axioms dense_upper
end Erdos272.Nonstarred.Cutoff820.AllOrders.Reference
