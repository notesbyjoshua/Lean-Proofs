import Nonstarred.Cutoff820.AllOrders.Geometry
import Nonstarred.Cutoff820.AllOrders.FamilyPrices
import Nonstarred.NearStarLean.RootedWitness
namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical
variable {A B : Finset ℕ} {c n : ℕ} {F C : Finset (Finset ℕ)}

noncomputable def deficiencies (A : Finset ℕ) (c : ℕ) :=
  ((A.erase c).powersetCard 2).filter fun e => insert c e ∈ intrinsic A

theorem has_deficiency (ha : ¬NonemptyAP A) (hc : c ∈ A) :
    (deficiencies A c).Nonempty := by
  obtain ⟨x,y,z,ht,he⟩ := rooted_defective_triple ha hc
  obtain ⟨hxy,hyz,hx,hy,hz,hbad⟩ := ht
  let t : Finset ℕ := {x,y,z}
  have htc : c ∈ t := by simpa [t] using he
  have sub : t ⊆ A :=
    insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
  have hcard : t.card = 3 := by
    unfold t
    rw [card_insert_of_not_mem (by simp [hxy.ne,(hxy.trans hyz).ne]),card_pair hyz.ne]
  refine ⟨t.erase c,mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨erase_subset_erase _ sub,by rw [card_erase_of_mem htc,hcard]⟩,?_⟩⟩
  rw [insert_erase htc]
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub,hcard⟩,?_⟩
  intro P hp hap hs
  exact hbad ((tripleHull_subset_of_AP hap (hs (by simp [t])) (hs (by simp [t]))
    (hs (by simp [t]))).trans hp)

noncomputable def coveredPairs (n c : ℕ) (F : Finset (Finset ℕ)) :=
  (missing (noncentralGround n c) (edges F (noncentralGround n c) c)).filter
    (fun e => ∃ P ∈ F, NonemptyAP P ∧ insert c e ⊆ P)

noncomputable def singles (C : Finset (Finset ℕ)) (c : ℕ) :=
  C.filter fun A => (deficiencies A c).card = 1

theorem deficiency_stock (hF : Admissible n F) (hC : C ⊆ crookedMembers F)
    (hsize : ∀ A ∈ C, 4 ≤ A.card) :
    (∑ A ∈ C, (deficiencies A c).card) + (coveredPairs n c F).card ≤
    (missing (noncentralGround n c) (edges F (noncentralGround n c) c)).card := by
  let U := noncentralGround n c
  let M := missing U (edges F U c)
  have hf : C ⊆ F := hC.trans (filter_subset _ _)
  have h : (C.sigma (fun A => deficiencies A c)).card ≤ (M \ coveredPairs n c F).card := by
    apply card_le_card_of_injOn (fun p : Σ _ : Finset ℕ, Finset ℕ => p.2)
    · rintro ⟨A,e⟩ hp
      obtain ⟨ha,he⟩ := mem_sigma.mp hp
      change A ∈ C at ha
      change e ∈ deficiencies A c at he
      obtain ⟨he,ht⟩ := mem_filter.mp he
      have hsub : A.erase c ⊆ U := by
        intro x hx
        obtain ⟨hne,hx⟩ := mem_erase.mp hx
        exact mem_erase.mpr ⟨hne,mem_Icc.mpr (hF.1.1.1 A (hf ha) x hx)⟩
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨powersetCard_mono hsub he,?_⟩,?_⟩
      · intro hedge
        have heq := intrinsic_private hF (hf ha)
          (show insert c e ∈ F from (mem_filter.mp hedge).2) ht (Subset.refl _)
        have h₁ := hsize A ha
        rw [heq,(mem_powersetCard.mp (mem_filter.mp ht).1).2] at h₁
        omega
      · intro hcov
        obtain ⟨_,P,hp,hap,hs⟩ := mem_filter.mp hcov
        have heq := intrinsic_private hF (hf ha) hp ht hs
        exact (mem_filter.mp (hC ha)).2 (heq.symm ▸ hap)
    · rintro ⟨A,e⟩ hp ⟨B,f⟩ hq h'
      change e = f at h'
      subst f
      obtain ⟨ha,he⟩ := mem_sigma.mp hp
      obtain ⟨hb,hb'⟩ := mem_sigma.mp hq
      have eq : A = B := intrinsic_private hF (hf ha) (hf hb) (mem_filter.mp he).2
        (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hb').2).1).1
      subst B
      rfl
  rw [card_sigma] at h
  exact (Nat.add_le_add_right h _).trans (card_sdiff_add_card_eq_card
    (show coveredPairs n c F ⊆ M from filter_subset _ _)).le

theorem deficiency_budget (hF : Admissible n F) (hC : C ⊆ crookedMembers F)
    (hsize : ∀ A ∈ C, 4 ≤ A.card) (hc : ∀ A ∈ C, c ∈ A) :
    2*C.card + (coveredPairs n c F).card ≤
      (missing (noncentralGround n c) (edges F (noncentralGround n c) c)).card +
      (singles C c).card := by
  have hrow (A) (ha : A ∈ C) :
      2 ≤ (deficiencies A c).card + if (deficiencies A c).card = 1 then 1 else 0 := by
    have := card_pos.mpr (has_deficiency (mem_filter.mp (hC ha)).2 (hc A ha))
    split <;> omega
  have hs := sum_le_sum hrow
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,sum_add_distrib,sum_boole,Nat.cast_id] at hs
  have := deficiency_stock (c := c) hF hC hsize
  unfold singles
  omega

#print axioms deficiency_budget
end Erdos272.Nonstarred.Cutoff820.AllOrders
