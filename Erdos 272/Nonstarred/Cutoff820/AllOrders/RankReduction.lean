import Nonstarred.Cutoff820.AllOrders.LowCount
import Nonstarred.Cutoff820.AllOrders.DenseBranch
import Nonstarred.Cutoff820.AllOrders.Deficiencies

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

noncomputable def fullBudget (n b j e : ℕ) (F : Finset (Finset ℕ)) :=
  n.choose 3 - ((occupied n F).card + (n-1)^2/4) + fullTable n b j * e +
    ∑ i ∈ Ico 1 j, (fullTable n b (i+1)-fullTable n b i)*lowCap n b i

def PriceTests (n b e : ℕ) (F : Finset (Finset ℕ)) :=
  ∀ j, 2*j ≤ b → fullTable n b j * (crookedMembers F).card ≤ fullBudget n b j e F

noncomputable def rootedLargeCrooked (F : Finset (Finset ℕ)) (c : ℕ) :=
  (crookedMembers F).filter fun A => c ∈ A ∧ 4 ≤ A.card

/-- Necessary conditions on a violation, with no numerical certificates or
structural assumptions supplied as premises. -/
theorem rank_witnesses {n : ℕ} {F : Finset (Finset ℕ)} (hn : 820 ≤ n) (hF : Admissible n F)
    (hbig : n.choose 2+1 < F.card) :
    ∃ r s c, 2 ≤ r ∧ r ≤ s ∧ 6 < s ∧ s + (3*n+2)/10 < n ∧
      (shortCore n F r).card ≤ 1 ∧ (∀ j < r, 1 < (shortCore n F j).card) ∧
      shortCore n F s = ∅ ∧ c ∈ shortCore n F (s-1) ∧
      (∃ B ∈ F, c ∉ B ∧ B.card = s) ∧
      PriceTests n r (n-2) F ∧ PriceTests n s (contactBudget n s) F ∧
      (let V := noncentralGround n c
       let R := rootedLargeCrooked F c
       2*R.card + (coveredPairs n c F).card ≤
         (missing V (edges F V c)).card + (singles R c).card ∧
       ((shortRows F).card ≤ n-1 ∨
         (2*n < 25*s ∧ (1350 ≤ n → 17*n < 200*s) ∧
          200*(n.choose 2+1) + 261*V.card + 200*((pairSites F V c).card+
            (crookedOff F c).card) + 28*(enclosures F V c).card <
            200*F.card + 28*(missing V (edges F V c)).card))) := by
  obtain ⟨r,s,c,hrs,hs,hu,hr,hfirst,he,hc,⟨B,hb,hcb,hsize⟩,_⟩ :=
    strict_thresholds hn hF hbig
  have hr2 : 2 ≤ r := by
    by_contra! h
    have sub : Icc 1 n ⊆ shortCore n F r := by
      intro t ht
      exact mem_shortCore.mpr ⟨ht,fun A ha hl => by have := row_min hF A ha; omega⟩
    have hle := (card_le_card sub).trans hr
    rw [Nat.card_Icc,Nat.add_sub_cancel] at hle
    omega
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (hfirst (r-1) (by omega))
  have hmin (A) (ha : A ∈ F) (hnot : c ∉ A) : s ≤ A.card := by
    by_contra! h
    exact hnot ((mem_shortCore.mp hc).2 A ha (by omega))
  refine ⟨r,s,c,hr2,hrs,hs,hu,hr,hfirst,he,hc,⟨B,hb,hcb,hsize⟩,?_,?_,?_⟩
  · intro j hj
    let E := (crookedMembers F).filter fun A => A.card < r
    have sub : E ⊆ crookedMembers F := filter_subset _ _
    have hf : E ⊆ F := sub.trans (filter_subset _ _)
    have pair (A) (ha : A ∈ E) : x ∈ A ∧ y ∈ A := by
      have hl : A.card < r := (mem_filter.mp ha).2
      exact ⟨(mem_shortCore.mp hx).2 A (hf ha) (by omega),
        (mem_shortCore.mp hy).2 A (hf ha) (by omega)⟩
    have hh := jain_pair hF sub hxy pair (on_board hF sub)
    rw [Nat.card_Icc,Nat.add_sub_cancel] at hh
    exact full_partition hF hr2 hj hh (fun _ ha he' =>
      le_of_not_gt fun hl => he' (mem_filter.mpr ⟨ha,hl⟩))
  · intro j hj
    have h := rooted_contact hF (mem_shortCore.mp hc).1 hb hcb
    rw [hsize] at h
    have hh : (rootedMembers (crookedMembers F) c).card ≤ contactBudget n s := by
      unfold contactBudget
      omega
    exact full_partition hF (by omega : 2 ≤ s) hj hh (fun A ha hex =>
      hmin A (mem_filter.mp ha).1 (fun h' => hex (mem_filter.mpr ⟨ha,h'⟩)))
  · intro V R
    refine ⟨deficiency_budget hF (show R ⊆ crookedMembers F from filter_subset _ _)
      (fun _ h => (mem_filter.mp h).2.2) (fun _ h => (mem_filter.mp h).2.1),?_⟩
    by_cases h : (shortRows F).card ≤ n-1
    · exact Or.inl h
    have hc₃ := shortCore_antitone (by omega : 3 ≤ s-1) hc
    have hd := lt_of_lt_of_le (lt_of_not_ge h) (short_rows_bound hF hc₃)
    have bad := mt (dense_small n c hn hF hc₃ (lt_of_not_ge h) hb hcb) (not_le_of_gt hbig)
    exact Or.inr ⟨by omega,by omega,lt_of_not_ge fun price => (not_lt_of_ge hbig.le)
      (geometric_last_branch hn hF (mem_shortCore.mp hc).1 hb hcb (by omega) hd price)⟩

#print axioms rank_witnesses

theorem rank_reduction {n : ℕ} {F : Finset (Finset ℕ)} (hn : 820 ≤ n) (hF : Admissible n F)
    (hbig : n.choose 2+1 < F.card) :
    ∃ r s c, 2 ≤ r ∧ r ≤ s ∧ 6 < s ∧ s + (3*n+2)/10 < n ∧
      (shortCore n F r).card ≤ 1 ∧ shortCore n F s = ∅ ∧ c ∈ shortCore n F (s-1) ∧
      (∃ B ∈ F, c ∉ B ∧ B.card = s) ∧
      PriceTests n r (n-2) F ∧ PriceTests n s (contactBudget n s) F ∧
      (let V := noncentralGround n c
       let R := rootedLargeCrooked F c
       2*R.card + (coveredPairs n c F).card ≤
         (missing V (edges F V c)).card + (singles R c).card ∧
       ((shortRows F).card ≤ n-1 ∨
         (2*n < 25*s ∧ (1350 ≤ n → 17*n < 200*s) ∧
          200*(n.choose 2+1) + 261*V.card + 200*((pairSites F V c).card+
            (crookedOff F c).card) + 28*(enclosures F V c).card <
            200*F.card + 28*(missing V (edges F V c)).card))) := by
  obtain ⟨r,s,c,h₁,h₂,h₃,h₄,h₅,_,h⟩ := rank_witnesses hn hF hbig
  exact ⟨r,s,c,h₁,h₂,h₃,h₄,h₅,h⟩

#print axioms rank_reduction
end Erdos272.Nonstarred.Cutoff820.AllOrders
