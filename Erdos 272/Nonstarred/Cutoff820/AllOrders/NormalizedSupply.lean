import Nonstarred.Cutoff820.AllOrders.NormalizedChecks

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized

def tripleRaw (n u : ℕ) :=
  (n^3+2*n-3*n^2)/6 - (n-1)^2/4 + ((u+1)^3 + 12*u*n + 3*n^2 + 2*n)/12

def poly (c d n : ℕ) := 2*n^3+c*n+d

/-- After division by n² this polynomial decreases up to a single minimum
and then increases. Compare to one endpoint by the sign at n itself. -/
theorem poly_extreme {l n N : ℕ} (hl : l ≤ n) (hn : n ≤ N) (hp : 0 < n)
    (c d : ℕ) :
    poly c d n*l^2 ≤ poly c d l*n^2 ∨ poly c d n*N^2 ≤ poly c d N*n^2 := by
  rcases le_total (2*n^3) (c*n+2*d) with h|h
  · left
    have ht : 2*n^2*l^2 ≤ c*n*l+d*(n+l) := by
      apply Nat.le_of_mul_le_mul_left _ hp
      have hx := Nat.mul_le_mul_left l hl
      nlinarith only [Nat.mul_le_mul_right (l^2) h,Nat.mul_le_mul_left (c*n) hx,
        Nat.mul_le_mul_left d hx,Nat.mul_le_mul_left d (Nat.pow_le_pow_left hl 2)]
    have hh := Nat.mul_le_mul_right (n-l) ht
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hl
    subst n
    rw [Nat.add_sub_cancel_left] at hh
    unfold poly
    nlinarith only [hh]
  right
  have ht : c*n*N+d*(n+N) ≤ 2*n^2*N^2 := by
    apply Nat.le_of_mul_le_mul_left _ hp
    have hx := Nat.mul_le_mul_right N hn
    nlinarith only [Nat.mul_le_mul_right (N^2) h,Nat.mul_le_mul_left (c*n) hx,
      Nat.mul_le_mul_left d hx,Nat.mul_le_mul_left d (Nat.pow_le_pow_left hn 2)]
  have hh := Nat.mul_le_mul_right (N-n) ht
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hn
  subst N
  rw [Nat.add_sub_cancel_left] at hh
  unfold poly
  nlinarith only [hh]

def envelope (n u : ℕ) := poly (12*(u+1)) ((u+1)^3+6) n

theorem triple_envelope {n : ℕ} (hn : 820 ≤ n) (u : ℕ) :
    12*tripleRaw n u + 6*n^2 ≤ envelope n u := by
  have ht : (n-1)^2 + 2*n = n^2+1 := by
    have he := Nat.sub_add_cancel (show 1 ≤ n by omega)
    nlinarith only [congrArg (fun t => t^2) he,he]
  have hb : 820*n^2 ≤ n^3 := by nlinarith only [Nat.mul_le_mul_right (n^2) hn]
  unfold tripleRaw envelope poly
  rw [mul_assoc 12 (u+1),add_mul u 1,one_mul,mul_add 12 (u*n) n,← mul_assoc 12 u n]
  omega

def Record.enough (i : Record) (n : ℕ) : Prop :=
  scale*envelope n i.u ≤ (12*i.K+6*scale)*n^2

instance (i : Record) (n : ℕ) : Decidable (i.enough n) := by
  unfold Record.enough
  infer_instance

def Record.supplyTest (i : Record) (q : Box) : Bool :=
  decide (scale*tripleRaw q.l i.u ≤ i.K*q.l^2 ∧
    scale*tripleRaw q.N i.u ≤ i.K*q.N^2 ∧
    (q.l+1 ≤ q.N-1 → i.enough (q.l+1) ∧ i.enough (q.N-1)))

theorem Record.supply_sound {i : Record} {q : Box} {n : ℕ} (hc : i.supplyTest q)
    (hb : 820 ≤ q.l) (hl : q.l ≤ n) (hn : n ≤ q.N) :
    scale*tripleRaw n i.u ≤ i.K*n^2 := by
  simp only [supplyTest,decide_eq_true_eq] at hc
  rcases eq_or_lt_of_le hl with rfl|hl
  · exact hc.1
  rcases eq_or_lt_of_le hn with rfl|hn
  · exact hc.2.1
  obtain ⟨ha,hb'⟩ := hc.2.2 (by omega)
  have lift {t : ℕ} (ht : 0 < t) (he : i.enough t)
      (h : envelope n i.u*t^2 ≤ envelope t i.u*n^2) : i.enough n := by
    unfold enough at *
    apply Nat.le_of_mul_le_mul_right _ (show 0 < t^2 from Nat.pow_pos ht)
    nlinarith only [Nat.mul_le_mul_left scale h,Nat.mul_le_mul_right (n^2) he]
  have hh : i.enough n := by
    rcases poly_extreme (l := q.l+1) (N := q.N-1) (n := n) (by omega) (by omega)
        (by omega) (12*(i.u+1)) ((i.u+1)^3+6) with h|h
    · exact lift (by omega) ha h
    exact lift (by omega) hb' h
  unfold enough at hh
  nlinarith only [hh,Nat.mul_le_mul_left scale (triple_envelope (by omega : 820 ≤ n) i.u)]

def supplyTest (b : Node) : Bool := b.records.all (fun i => i.supplyTest b.box)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

theorem direct_supply : direct.all (fun g => g.tree.verify supplyTest) = true := by decide +kernel
theorem bridge_supply : bridge.all (fun g => g.tree.verify supplyTest) = true := by decide +kernel

theorem supply_verified {n : ℕ} {g : Group}
    (hg : g ∈ (if n < 1000 then direct else bridge)) :
    g.tree.all (fun b => supplyTest b = true) := by
  apply Tree.verified
  split at hg
  · exact List.all_eq_true.mp direct_supply g hg
  exact List.all_eq_true.mp bridge_supply g hg

end Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized
