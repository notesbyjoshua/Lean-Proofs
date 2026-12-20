import Nonstarred.Cutoff820.AllOrders.SieveLines

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

def idx (A : Finset ℕ) (x : ℕ) := (A.filter (· < x)).card

variable {A P : Finset ℕ} {x y d : ℕ}

theorem idx_lt (hx : x ∈ A) (h : x < y) : idx A x < idx A y := by
  apply card_lt_card
  exact ⟨fun _ ht => mem_filter.mpr ⟨(mem_filter.mp ht).1,lt_trans (mem_filter.mp ht).2 h⟩,
    fun sub => (lt_irrefl x) (mem_filter.mp (sub (mem_filter.mpr ⟨hx,h⟩))).2⟩

theorem idx_bound (hx : x ∈ A) : idx A x < A.card :=
  card_lt_card ⟨filter_subset _ _,fun sub => (lt_irrefl x) (mem_filter.mp (sub hx)).2⟩

theorem idx_inj (hx : x ∈ A) (hy : y ∈ A) (he : idx A x = idx A y) : x = y := by
  rcases lt_trichotomy x y with l|l|l
  · exact ((idx_lt hx l).ne he).elim
  · exact l
  · exact ((idx_lt hy l).ne he.symm).elim

abbrev Run := ℕ × Finset ℕ
noncomputable def runs (A : Finset ℕ) :=
  ((Icc 1 (A.sup id)) ×ˢ A.powerset).filter fun r =>
    3 ≤ r.2.card ∧ ∃ x ∈ A, r.2 = component A x r.1

namespace Run
variable {r : Run}
def len (r : Run) := r.2.card
noncomputable def start (r : Run) := if h : r.2.Nonempty then r.2.min' h else 0
noncomputable def atSite (r : Run) (i : ℕ) := start r + i*r.1

theorem data (h : r ∈ runs A) : 0 < r.1 ∧ r.2 ⊆ A ∧ 3 ≤ len r ∧
    len r ≤ longest A ∧ Line r.2 r.1 := by
  obtain ⟨hu,hl,x,hx,he⟩ := mem_filter.mp h
  have hd : 0 < r.1 := (mem_Icc.mp (mem_product.mp hu).1).1
  refine ⟨hd,mem_powerset.mp (mem_product.mp hu).2,hl,?_,?_⟩
  · unfold len
    rw [he]
    exact component_cap hx hd
  · rw [he]
    exact component_line _ _ _

theorem site_rep (h : r ∈ runs A) (x : ℕ) :
    x ∈ r.2 ↔ ∃ i < len r, x = atSite r i := by
  obtain ⟨hd,_,hl,_,line⟩ := data h
  have hn := card_pos.mp (show 0 < r.2.card from lt_of_lt_of_le (by decide : 0 < 3) hl)
  have ha : start r = r.2.min' hn := by simp [start,hn]
  have hmin : start r ∈ r.2 := ha.symm ▸ min'_mem _ _
  let b := r.2.max' hn
  have hb : b ∈ r.2 := max'_mem _ _
  let k := (b-start r)/r.1+1
  have rep (z) : z ∈ r.2 ↔ ∃ i < k, z = atSite r i := by
    constructor
    · intro hz
      have h₁ : start r ≤ z := by rw [ha]; exact min'_le _ z hz
      have h₂ : z ≤ b := le_max' _ z hz
      obtain ⟨i,hi⟩ := (Nat.modEq_iff_dvd' h₁).mp (line _ hmin _ hz).residue
      rw [mul_comm] at hi
      refine ⟨i,Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd).mpr (by omega)),?_⟩
      unfold atSite
      omega
    · rintro ⟨i,hi,rfl⟩
      have := (Nat.le_div_iff_mul_le hd).mp (Nat.le_of_lt_succ hi)
      have hh : start r ≤ b := by rw [ha]; exact min'_le _ b hb
      unfold atSite
      exact (line _ hmin _ hb).fill _ (by omega) (by omega) (by simp [Nat.ModEq])
  have hi : Function.Injective (atSite r) :=
    fun _ _ eq => (Nat.mul_left_inj hd.ne').mp (Nat.add_left_cancel eq)
  have he : (range k).image (atSite r) = r.2 := by
    ext z
    simp only [rep,mem_image,mem_range]
    exact exists_congr (fun _ => and_congr_right (fun _ => eq_comm))
  have hk : len r = k := by
    unfold len
    rw [← he,card_image_of_injective _ hi,card_range]
  rw [hk]
  exact rep x

theorem site_mem (h : r ∈ runs A) {i : ℕ} (hi : i < len r) : atSite r i ∈ A :=
  (data h).2.1 ((site_rep h _).mpr ⟨i,hi,rfl⟩)

theorem step (r : Run) (i : ℕ) : atSite r (i+1) = atSite r i + r.1 := by
  simp [atSite,Nat.add_mul,add_assoc]

end Run
#print axioms Run.site_rep
end Erdos272.Nonstarred.Cutoff820.AllOrders
