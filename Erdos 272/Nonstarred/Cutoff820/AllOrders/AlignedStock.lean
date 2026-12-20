import Nonstarred.Cutoff820.AllOrders.PivotStock

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical
variable {n c Z s d i : ℕ} {A : Finset ℕ} {F S : Finset (Finset ℕ)}

theorem same_line {x y : ℕ} (ha : APWithStep A d) (hx : x ∈ A) (hy : y ∈ A) :
    x%d = y%d := by
  obtain ⟨a,k,_,h⟩ := ha
  obtain ⟨u,_,rfl⟩ := (h _).mp hx
  obtain ⟨v,_,rfl⟩ := (h _).mp hy
  simp only [Nat.add_mul_mod_self_right]

private theorem line_gap {x y : ℕ} (he : x%d = y%d) (h : x < y) : x+d ≤ y := by
  have hx := Nat.mod_add_div x d
  have hy := Nat.mod_add_div y d
  have hl : x/d < y/d := by
    by_contra! hn
    have := Nat.mul_le_mul_left d hn
    omega
  have hm := Nat.mul_le_mul_left d (show x/d+1 ≤ y/d from hl)
  rw [Nat.mul_add,Nat.mul_one] at hm
  omega

private theorem fill_line {x y v : ℕ} (ha : APWithStep A d)
    (hx : x ∈ A) (hy : y ∈ A) (he : x%d = v%d)
    (hl : x < v+d) (hr : v < y+d) : v ∈ A := by
  obtain ⟨a,k,hk,h⟩ := ha
  obtain ⟨u,_,rfl⟩ := (h _).mp hx
  obtain ⟨j,hj,rfl⟩ := (h _).mp hy
  rw [Nat.add_mul_mod_self_right] at he
  have h₁ : a ≤ v := by
    by_contra! hlt
    have := line_gap he.symm hlt
    omega
  have h₂ := Nat.mod_add_div v d
  have h₃ := Nat.mod_add_div a d
  have h₄ := Nat.div_le_div_right h₁ (c := d)
  have eq : v = a+(v/d-a/d)*d := by
    rw [Nat.mul_comm _ d,Nat.mul_sub]
    have := Nat.mul_le_mul_left d h₄
    omega
  apply (h _).mpr
  refine ⟨v/d-a/d,?_,eq⟩
  by_contra! he'
  have hmul := Nat.mul_le_mul_right d (show j+1 ≤ v/d-a/d by omega)
  rw [Nat.add_mul,Nat.one_mul] at hmul
  omega

/-- A pitch class is aligned if some row at that pitch contains the center.
At pitch two the only alternative consists of odd-distance rows. -/
theorem center_residue (hF : Admissible n F) (ha : A ∈ F) (hd : APWithStep A d)
    (h : (∃ B ∈ F, c ∈ B ∧ APWithStep B d) ∨
      (d = 2 ∧ ¬ ∃ B ∈ F, ∀ x ∈ B, ¬ 2 ∣ (c-x)+(x-c))) :
    ∀ x ∈ A, x%d = c%d := by
  intro x hx
  rcases h with ⟨B,hb,hc,he⟩|⟨rfl,ho⟩
  · have hm : (A ∩ B).Nonempty := by
      by_cases h : A = B
      · subst B; exact ⟨x,mem_inter.mpr ⟨hx,hx⟩⟩
      · exact nonempty_iff_ne_empty.mpr (nonemptyAP_ne_empty (hF.1.1.2 _ ha _ hb h))
    obtain ⟨y,hy⟩ := hm
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hy
    exact (same_line hd hx h₁).trans (same_line he h₂ hc)
  · by_contra hn
    apply ho
    refine ⟨A,ha,fun y hy => ?_⟩
    have := same_line hd hx hy
    omega

/-- Both grid points bracketing a possibly off-grid pivot belong to
every aligned omitter. Either one gives a valid length rectangle. -/
theorem aligned_rectangle (hs : 1 ≤ s) (hd : 0 < d)
    (hF : Admissible n F) (hSF : S ⊆ F)
    (hS : ∀ A ∈ S, c ∉ A ∧ s ≤ A.card ∧ APWithStep A d ∧ ∀ x ∈ A, x%d = c%d)
    (hp : ∀ A ∈ S, ∃ x ∈ A, ∃ y ∈ A, x ≤ c+Z ∧ c+Z ≤ y)
    (hl : i*d < Z+d) (hr : Z < i*d+d) (hne : S.Nonempty) :
    1 ≤ i ∧ i ≤ (n-c)/d ∧
    8*S.card + (2*i+1-2*s)^2 + (2*((n-c)/d-i+1)+1-2*s)^2 ≤
      (2*((n-c)/d+1)+1-2*s)^2+1 := by
  have right (A) (ha : A ∈ S) (x) (hx : x ∈ A) : c+d ≤ x := by
    obtain ⟨ho,_,hstep,hres⟩ := hS A ha
    obtain ⟨_,_,y,hy,_,hy'⟩ := hp A ha
    apply line_gap (hres _ hx).symm
    by_contra! h
    exact ho (fill_line hstep hx hy (hres _ hx) (by omega) (by omega))
  have common (A) (ha : A ∈ S) : c+i*d ∈ A := by
    obtain ⟨x,hx,y,hy,hx',hy'⟩ := hp A ha
    exact fill_line (hS A ha).2.2.1 hx hy
      (by rw [Nat.add_mul_mod_self_right]; exact (hS A ha).2.2.2 _ hx) (by omega) (by omega)
  obtain ⟨D,hD⟩ := hne
  have h₁ := right D hD _ (common D hD)
  have h₂ := (hF.1.1.1 _ (hSF hD) _ (common D hD)).2
  have hlow : 1 ≤ i := by
    by_contra h
    have : i = 0 := by omega
    subst i
    omega
  have hu : i ≤ (n-c)/d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  refine ⟨hlow,hu,?_⟩
  have board (A) (ha : A ∈ S) (x) (hx : x ∈ A) :
      c+i*d ≤ x+(i-1)*d ∧ x ≤ c+i*d+((n-c)/d-i)*d := by
    have hh := right A ha x hx
    have hn := (hF.1.1.1 _ (hSF ha) _ hx).2
    have hmod := (hS A ha).2.2.2 _ hx
    have hx' : x ≤ c+((n-c)/d)*d := by
      by_contra hnot
      have h := line_gap (show (c+(n-c)/d*d)%d = x%d by
        rw [Nat.add_mul_mod_self_right,hmod]) (show c+(n-c)/d*d < x by omega)
      have := Nat.mod_add_div (n-c) d
      rw [Nat.mul_comm d] at this
      have := Nat.mod_lt (n-c) hd
      omega
    rw [Nat.sub_mul,Nat.one_mul,Nat.sub_mul]
    have := Nat.mul_le_mul_right d hu
    omega
  have h := shared_rectangle (v := c+i*d) hs hd
    (fun A ha => ⟨common A ha,(hS A ha).2.1,(hS A ha).2.2.1⟩) board
  rw [Nat.sub_add_cancel hlow,show i+((n-c)/d-i+1) = (n-c)/d+1 by omega] at h
  exact h

#print axioms center_residue
#print axioms aligned_rectangle
end Erdos272.Nonstarred.Cutoff820.AllOrders
