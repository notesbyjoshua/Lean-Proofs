import Nonstarred.Cutoff820.AllOrders.FiberDichotomy
import Nonstarred.Cutoff820.AllOrders.FiberLift

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber
open Finset
open scoped Classical

variable {n N k d u y t ρ w x p X h Δ : ℕ} {F S C : Finset (Finset ℕ)}
variable {P : Finset ℕ → Finset ℕ} {a : Finset ℕ → ℕ}

/-- This covers inactive numerical tests, including the far case
where the proposed triangle has no positive lower requirement. -/
theorem clique_board (B : BlockClique n k d u y F C P a) : C.card ≤ n := by
  obtain ⟨D,hd,he,_⟩ := B.select (R := fun _ => True) (by
    intro A ha
    obtain ⟨x,hx⟩ := (B.core A ha).label B.admiss (B.sub ha)
    exact ⟨x,hx,trivial⟩)
  rw [← he]
  simpa [Nat.card_Icc] using card_le_card hd

theorem far_cap (hn : n ≤ N) (hp : p ≤ S.card)
    (hb : S.card ≤ w*(n-ρ-w)+tri (n+1-C.card-w))
    (hc : ∃ j, w*(N-ρ-w)+tri j < p ∧ N-w-j ≤ X) : C.card ≤ X := by
  obtain ⟨j,hj,hX⟩ := hc
  have he := Nat.mul_le_mul_left w (show n-ρ-w ≤ N-ρ-w by omega)
  have hi : w*(n-ρ-w)+tri j < p := by omega
  have := far_inversion (hp.trans hb) hi
  omega

theorem cap_monotone {q : ℕ} (h : p ≤ q) : cutCap n q w ≤ cutCap n p w := by
  unfold cutCap
  by_cases ha : 2*w < n+1 ∧ w*(n+1-w) < p
  · rw [if_pos ha,if_pos (And.intro ha.1 (ha.2.trans_le h))]
    exact Nat.sub_le_sub_left (Nat.sqrt_le_sqrt (by omega)) _
  rw [if_neg ha]
  split <;> omega

/-- The first cut calculation uses the enlarged board directly. -/
theorem upper_cut (B : BlockClique n k d u y F C P a)
    (ht : t = cliqueWidth d u) (hw : w = (t-1)*d) (hrp : ρ = (k-t)*d+1)
    (hk : 2*t ≤ k+1) (hd : 0 < d) (hs : S ⊆ ordinaryRows F)
    (hlen : ∀ I ∈ S, t*d ≤ I.card) (hp : 0 < p) (hq : p ≤ S.card)
    (hcut : cutCap n p w ≤ X)
    (hfar : 4*p ≤ (n+1-ρ)^2 → ∃ j, w*(n-ρ-w)+tri j < p ∧ n-w-j ≤ X) :
    C.card ≤ X := by
  rcases clique_alternatives B ht hw hrp hk hd hs hlen (card_pos.mp (hp.trans_le hq))
    with hc|⟨hr,hb⟩
  · exact hc.trans ((cap_monotone hq).trans hcut)
  exact far_cap le_rfl hq hb (hfar (by omega))

/-- The second calculation transfers the actual missing stock to the
low endpoint x of a range, using N only for the far triangle. -/
theorem lower_cut (B : BlockClique n k d u y F C P a)
    (ht : t = cliqueWidth d u) (hw : w = (t-1)*d) (hrp : ρ = (k-t)*d+1)
    (hk : 2*t ≤ k+1) (hd : 0 < d) (hlen : t*d ≤ h)
    (hx : x ≤ n) (hn : n ≤ N) (hm : 2*h ≤ x+1) (hrx : ρ ≤ x)
    (hdef : stockValue n h ≤ (longOrdinary F h).card+Δ)
    (hp : 0 < p) (hq : p+Δ ≤ stockValue x h)
    (hcut : 2*w < x+1 ∧ w*(x+1-w) < p ∧ cutCap x p w ≤ X)
    (hfar : 4*p ≤ (x+1-ρ)^2 → ∃ j, w*(N-ρ-w)+tri j < p ∧ N-w-j ≤ X) :
    C.card ≤ X := by
  have ht2 : 2 ≤ t := by rw [ht]; exact Nat.le_add_right _ _
  have hh : 1 ≤ h := (Nat.mul_pos (show 0 < t by omega) hd).trans_le hlen
  rw [← stock_eval _ _ hh] at hdef hq
  have he := Erdos272.Nonstarred.Cutoff820.AllOrders.stock_mono h hx
  have hi : p ≤ (longOrdinary F h).card := by omega
  have hg := stock_rise (q := (longOrdinary F h).card) (p := p) hx hh hm (by omega)
  have hs : longOrdinary F h ⊆ ordinaryRows F := filter_subset _ _
  rcases clique_alternatives B ht hw hrp hk hd hs
    (fun I hI => hlen.trans (mem_filter.mp hI).2) (card_pos.mp (hp.trans_le hi))
    with hc|⟨hr,hb⟩
  · have hs' := midpoint_stock hh hm
    exact hc.trans ((cut_lift hx (by omega) hg hcut.1 hcut.2.1).trans hcut.2.2)
  exact far_cap hn hi hb (hfar (rectangle_guard hx (by omega) hrx hg hr))

#print axioms prefix_sites
#print axioms grid_bound
#print axioms charge_grid
#print axioms grid_rectangle
#print axioms clique_alternatives
#print axioms midpoint_stock
#print axioms stock_rise
#print axioms rectangle_guard
#print axioms cut_lift
#print axioms clique_board
#print axioms far_cap
#print axioms cap_monotone
#print axioms upper_cut
#print axioms lower_cut

end Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber
