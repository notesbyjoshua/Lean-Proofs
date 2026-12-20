import Nonstarred.Cutoff820.AllOrders.LastBranch

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

variable {n c : ℕ} {F : Finset (Finset ℕ)} {U : Finset ℕ}

def edges (F : Finset (Finset ℕ)) (U : Finset ℕ) (c : ℕ) :=
  (U.powersetCard 2).filter (fun e => insert c e ∈ F)

def pairSites (F : Finset (Finset ℕ)) (U : Finset ℕ) (c : ℕ) :=
  U.filter (fun x => ({c,x} : Finset ℕ) ∈ F)

noncomputable def crookedOff (F : Finset (Finset ℕ)) (c : ℕ) :=
  (crookedMembers F).filter (fun D => c ∉ D)

def ordinaryOff (F : Finset (Finset ℕ)) (c a b : ℕ) :=
  Icc a b ∈ F ∧ c ∉ Icc a b

noncomputable def leftSites (F : Finset (Finset ℕ)) (U : Finset ℕ) (c : ℕ) :=
  U.filter (fun x => ∃ a b, ordinaryOff F c a b ∧ x < a)

noncomputable def rightSites (F : Finset (Finset ℕ)) (U : Finset ℕ) (c : ℕ) :=
  U.filter (fun y => ∃ a b, ordinaryOff F c a b ∧ b < y)

/-- Both endpoints strictly enclose one and the same interval omitter. -/
noncomputable def enclosures (F : Finset (Finset ℕ)) (U : Finset ℕ) (c : ℕ) :=
  (U.powersetCard 2).filter (fun e => ∃ x y a b, e = {x,y} ∧
    ordinaryOff F c a b ∧ x < a ∧ b < y)

theorem wings_disjoint (hF : Admissible n F) :
    Disjoint (leftSites F U c) (rightSites F U c) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨_,a,b,h,hx'⟩ := mem_filter.mp hx
  obtain ⟨_,d,e,g,hy'⟩ := mem_filter.mp hy
  obtain ⟨z,hz⟩ := admissible_members_meet hF h.1 g.1
  obtain ⟨hz₁,hz₂⟩ := mem_inter.mp hz
  exact (not_lt_of_ge ((mem_Icc.mp hz₁).1.trans (mem_Icc.mp hz₂).2)) (hy'.trans hx')

private theorem missed (hF : Admissible n F) {e : Finset ℕ}
    (he : e ∈ U.powersetCard 2) {a b : ℕ} (h : ordinaryOff F c a b)
    (hout : ∀ z ∈ e, z < a ∨ b < z) : e ∈ missing U (edges F U c) := by
  refine mem_sdiff.mpr ⟨he,fun hedge => ?_⟩
  obtain ⟨z,hz⟩ := admissible_members_meet hF h.1
    (show insert c e ∈ F from (mem_filter.mp hedge).2)
  obtain ⟨hi,hz'⟩ := mem_inter.mp hz
  have hze := (mem_insert.mp hz').resolve_left (fun eq => h.2 (eq ▸ hi))
  obtain ⟨ha,hb⟩ := mem_Icc.mp hi
  rcases hout z hze with hlt|hlt <;> omega

theorem left_missing (hF : Admissible n F) :
    (leftSites F U c).powersetCard 2 ⊆ missing U (edges F U c) := by
  intro e he
  have hu := powersetCard_mono (show leftSites F U c ⊆ U from filter_subset _ _) he
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp he
  have hn := card_pos.mp (show 0 < e.card by omega)
  obtain ⟨_,a,b,h,hx⟩ := mem_filter.mp (hs (max'_mem e hn))
  exact missed hF hu h (fun z hz => Or.inl (lt_of_le_of_lt (le_max' e z hz) hx))

theorem right_missing (hF : Admissible n F) :
    (rightSites F U c).powersetCard 2 ⊆ missing U (edges F U c) := by
  intro e he
  have hu := powersetCard_mono (show rightSites F U c ⊆ U from filter_subset _ _) he
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp he
  have hn := card_pos.mp (show 0 < e.card by omega)
  obtain ⟨_,a,b,h,hx⟩ := mem_filter.mp (hs (min'_mem e hn))
  exact missed hF hu h (fun z hz => Or.inr (lt_of_lt_of_le hx (min'_le e z hz)))

theorem enclosure_missing (hF : Admissible n F) :
    enclosures F U c ⊆ missing U (edges F U c) := by
  intro e he
  obtain ⟨hu,x,y,a,b,rfl,h,hx,hy⟩ := mem_filter.mp he
  apply missed hF hu h
  intro z hz
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl
  · exact Or.inl hx
  · exact Or.inr hy

theorem enclosure_cross (e) (he : e ∈ enclosures F U c) :
    ∃ x ∈ leftSites F U c, ∃ y ∈ rightSites F U c, e = {x,y} := by
  obtain ⟨hu,x,y,a,b,rfl,h,hx,hy⟩ := mem_filter.mp he
  have sub := (mem_powersetCard.mp hu).1
  exact ⟨x,mem_filter.mpr ⟨sub (by simp),a,b,h,hx⟩,
    y,mem_filter.mpr ⟨sub (by simp),a,b,h,hy⟩,rfl⟩

theorem geometric_discount (hF : Admissible n F) (U : Finset ℕ) (c : ℕ) :
    4*(enclosures F U c).card ≤ 2*(missing U (edges F U c)).card + U.card :=
  wing_discount (wings_disjoint hF) (union_subset (filter_subset _ _) (filter_subset _ _))
    (left_missing hF) (right_missing hF) (enclosure_missing hF) enclosure_cross

theorem geometric_last_branch (hn : 820 ≤ n) (hF : Admissible n F)
    (hc : c ∈ Icc 1 n) {W : Finset ℕ} (hw : W ∈ F) (hom : c ∉ W)
    (hfar : 3*(n-1) ≤ 10*(n-1-W.card)+4)
    (hd : n-1 < (pairSites F (noncentralGround n c) c).card +
      (edges F (noncentralGround n c) c).card)
    (price : let V := noncentralGround n c
             200*F.card + 28*(missing V (edges F V c)).card ≤
               200*(n.choose 2+1) + 261*V.card + 200*((pairSites F V c).card+
                 (crookedOff F c).card) + 28*(enclosures F V c).card) :
    F.card < n.choose 2 + 1 := by
  let V := noncentralGround n c
  have hsize : V.card = n-1 := by
    unfold V noncentralGround
    rw [card_erase_of_mem hc,Nat.card_Icc,Nat.add_sub_cancel]
  have hs : crookedOff F c ⊆ crookedMembers F := filter_subset _ _
  have board (A) (ha : A ∈ crookedOff F c) : A ⊆ V := by
    intro z hz
    exact mem_erase.mpr ⟨fun e => (mem_filter.mp ha).2 (e ▸ hz),on_board hF hs A ha hz⟩
  exact last_branch (E := edges F V c) (P := pairSites F V c) (Q := enclosures F V c)
    hn hF hsize hs (fun _ h => (mem_filter.mp h).2) board
    (filter_subset _ _) (fun _ h => (mem_filter.mp h).2) (filter_subset _ _)
    (fun _ h => (mem_filter.mp h).2) (by rwa [hsize]) hw hom (by rwa [hsize])
    (wings_disjoint hF) (union_subset (filter_subset _ _) (filter_subset _ _))
    (left_missing hF) (right_missing hF) (enclosure_missing hF) enclosure_cross price

#print axioms geometric_discount
#print axioms geometric_last_branch
end Erdos272.Nonstarred.Cutoff820.AllOrders
