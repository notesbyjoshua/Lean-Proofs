import Nonstarred.RefinedTailLean.EndpointCount

namespace Erdos272.Nonstarred

open Finset

theorem one_sided_avoider_endpoint_rectangle {n c : ℕ} {F S : Finset (Finset ℕ)}
    (hF : Admissible n F) (hSF : S ⊆ F) (hS : S.Nonempty)
    (hright : ∃ B ∈ S, ∀ x ∈ B, c < x) :
    ∃ L R : ℕ, c < L ∧ L ≤ R ∧ R ≤ n ∧
      (∀ B ∈ S, ∀ x ∈ B, (∀ y ∈ B, x ≤ y) → x ∈ Icc 1 L) ∧
      (∀ B ∈ S, ∀ x ∈ B, (∀ y ∈ B, y ≤ x) → x ∈ Icc R n) := by
  classical
  let lo := fun B : Finset ℕ => B.min.getD 0
  let hi := fun B : Finset ℕ => B.max.getD 0
  have hnon B (hB : B ∈ S) : B.Nonempty :=
    nonempty_iff_ne_empty.mpr (hF.1.2 B (hSF hB))
  have hlow B (hB : B ∈ S) : lo B = B.min' (hnon B hB) := by
    change B.min.getD 0 = _
    rw [← Finset.coe_min' (hnon B hB)]
    rfl
  have hhigh B (hB : B ∈ S) : hi B = B.max' (hnon B hB) := by
    change B.max.getD 0 = _
    rw [← Finset.coe_max' (hnon B hB)]
    rfl
  obtain ⟨A,hA,hL⟩ := exists_max_image S lo hS
  obtain ⟨B,hB,hR⟩ := exists_min_image S hi hS
  have hBhi : hi B ∈ B := by rw [hhigh B hB]; exact max'_mem _ _
  have hmeet : (A∩B).Nonempty := by
    by_cases h : A = B
    · subst B; simpa using hnon A hA
    · exact nonempty_iff_ne_empty.mpr (nonemptyAP_ne_empty (hF.1.1.2 A (hSF hA) B (hSF hB) h))
  obtain ⟨x,hx⟩ := hmeet
  have hLR : lo A ≤ hi B := by
    rw [hlow A hA,hhigh B hB]
    exact (min'_le A x (mem_inter.mp hx).1).trans (le_max' B x (mem_inter.mp hx).2)
  obtain ⟨C,hC,hCr⟩ := hright
  have hCLo : lo C ∈ C := by rw [hlow C hC]; exact min'_mem _ _
  refine ⟨lo A,hi B,(hCr _ hCLo).trans_le (hL C hC),hLR,(hF.1.1.1 B (hSF hB) _ hBhi).2,?_,?_⟩
  · intro C hC y hy hmin
    have hmem : lo C ∈ C := by rw [hlow C hC]; exact min'_mem _ _
    exact mem_Icc.mpr ⟨(hF.1.1.1 C (hSF hC) y hy).1,(hmin _ hmem).trans (hL C hC)⟩
  · intro C hC y hy hmax
    have hmem : hi C ∈ C := by rw [hhigh C hC]; exact max'_mem _ _
    exact mem_Icc.mpr ⟨(hR C hC).trans (hmax _ hmem),(hF.1.1.1 C (hSF hC) y hy).2⟩

theorem one_sided_avoiding_ap_budget {n c : ℕ} {F S : Finset (Finset ℕ)}
    (hn : 145 ≤ n) (hF : Admissible n F) (hSF : S ⊆ F) (hS : S.Nonempty)
    (hlarge : ∀ B ∈ F, c ∉ B → (n : ℝ)/12 < (B.card : ℝ))
    (havoid : ∀ B ∈ S, c ∉ B) (hAP : ∀ B ∈ S, NonemptyAP B) (hright : ∃ B ∈ S, ∀ x ∈ B, c < x) :
    ∃ L R : ℕ, c < L ∧ L ≤ R ∧ R ≤ n ∧
      (S.card : ℝ) ≤ (1565/1000 : ℝ)*(L-1 : ℕ)*(n-R : ℕ) +
        (3104/1000 : ℝ)*((L-1 : ℕ)+(n-R : ℕ))+12 := by
  obtain ⟨L,R,hc,hLR,hRn,hmin,hmax⟩ := one_sided_avoider_endpoint_rectangle hF hSF hS hright
  exact ⟨L,R,hc,hLR,hRn,large_avoiding_ap_endpoint_count hn hF hSF hlarge
    (fun A hA => ⟨havoid A hA,hAP A hA⟩) hmin hmax⟩

#print axioms one_sided_avoiding_ap_budget

end Erdos272.Nonstarred
