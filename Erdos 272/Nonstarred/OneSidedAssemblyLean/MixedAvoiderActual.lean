import Nonstarred.OneSidedAssemblyLean.CatalogueSum
import Nonstarred.OneSidedAssemblyLean.ReflectWitnesses

namespace Erdos272.Nonstarred

open Finset

def CenterExceptions (n c : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ B ∈ F, c ∉ B → ∃ E : Finset (Finset ℕ),
    (E.card : ℝ) ≤ n*tailExceptions (Real.log n) ∧
      ∀ A ∈ rootedMembers (crookedMembers F) c, A ∉ E → hittingDefect A B c

theorem actual_right_sided_avoider_budget {n c : ℕ} {F : Finset (Finset ℕ)}
    (hn : 1220000 ≤ n) (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hsize : n.choose 2+2 ≤ F.card)
    (hlarge : ∀ A ∈ F, c ∉ A → (n : ℝ)/12 < (A.card : ℝ))
    (hExc : CenterExceptions n c F)
    (hside : ∃ B ∈ apAvoiders F c, ∀ x ∈ B, c < x) :
    ((F.filter fun A => c ∉ A).card : ℝ) ≤ n*tailAvoiderRatio n (Real.log n) := by
  classical
  obtain ⟨L,R,hcL,hLR,hRn,hmin,hmax,⟨B,hB,_,hBL⟩,⟨C,hC,_,hCR⟩⟩ :=
    one_sided_attained_ends hF hside
  obtain ⟨hBF,hBc⟩ := mem_filter.mp (mem_filter.mp hB).1
  obtain ⟨hCF,hCc⟩ := mem_filter.mp (mem_filter.mp hC).1
  obtain ⟨E,hE₁,hE₂⟩ := hExc B hBF hBc
  exact actual_one_sided_from_attained_ends hn hF hc hsize hcL hLR hRn hlarge hmin hmax
    hBF hBL hCF hCc hCR hE₁ hE₂

theorem reflection_avoider_budget {n c : ℕ} {F : Finset (Finset ℕ)}
    (hn : 1220000 ≤ n) (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hsize : n.choose 2+2 ≤ F.card)
    (hlarge : ∀ A ∈ F, c ∉ A → (n : ℝ)/12 < (A.card : ℝ))
    (hExc : CenterExceptions n c F)
    (hside : ∃ B ∈ apAvoiders F c, ∀ x ∈ B, x < c) :
    ((F.filter fun A => c ∉ A).card : ℝ) ≤ n*tailAvoiderRatio n (Real.log n) := by
  classical
  let f := reflectMember n
  let G := F.image f
  let cr := reflectPoint n c
  have hcr : cr ∈ Icc 1 n := reflect_ground hc
  have hGround {A : Finset ℕ} (hA : A ∈ F) : A ⊆ Icc 1 n :=
    fun x hx => mem_Icc.mpr (hF.1.1.1 A hA x hx)
  have hmem {A : Finset ℕ} (hA : A ∈ F) : cr ∈ f A ↔ c ∈ A := reflect_mem_iff_ground (hGround hA) hc
  have hinj : Set.InjOn f (↑F : Set (Finset ℕ)) := by
    intro A hA B hB he
    change f A = f B at he
    have hh := congrArg f he
    change reflectMember n (reflectMember n A) = reflectMember n (reflectMember n B) at hh
    rwa [reflected_member_involutive (hGround hA),reflected_member_involutive (hGround hB)] at hh
  have hG : G.card = F.card := card_image_of_injOn hinj
  have havoid : G.filter (fun A => cr ∉ A) = (F.filter fun A => c ∉ A).image f := by
    ext A
    constructor
    · intro h
      obtain ⟨hA,hnA⟩ := mem_filter.mp h
      obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
      exact mem_image.mpr ⟨B,mem_filter.mpr ⟨hB,fun h => hnA ((hmem hB).mpr h)⟩,rfl⟩
    · intro h
      obtain ⟨B,hB,rfl⟩ := mem_image.mp h
      obtain ⟨hBF,hBc⟩ := mem_filter.mp hB
      exact mem_filter.mpr ⟨mem_image_of_mem _ hBF,fun h => hBc ((hmem hBF).mp h)⟩
  have hExc' : CenterExceptions n cr G := by
    intro B hBG hBc
    obtain ⟨B,hBF,rfl⟩ := mem_image.mp hBG
    obtain ⟨E,hEc,hE⟩ := hExc B hBF (fun ht => hBc ((hmem hBF).mpr ht))
    have hcard : ((E.image f).card : ℝ) ≤ E.card := by exact_mod_cast (card_image_le (s := E) (f := f))
    refine ⟨E.image f,hcard.trans hEc,?_⟩
    intro A hA hAe
    obtain ⟨hAM,hAc⟩ := mem_filter.mp hA
    obtain ⟨hAG,hAn⟩ := mem_filter.mp hAM
    obtain ⟨A,hAF,rfl⟩ := mem_image.mp hAG
    have hA' : A ∈ rootedMembers (crookedMembers F) c :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨hAF,
        fun h => hAn (reflection_preserves_AP (hGround hAF) h)⟩,(hmem hAF).mp hAc⟩
    exact reflect_hitting_witness (hGround hAF) (hE A hA' (fun ha => hAe (mem_image_of_mem _ ha)))
  have hlarge' : ∀ A ∈ G, cr ∉ A → (n : ℝ)/12 < (A.card : ℝ) := by
    intro A hA hAc
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
    change _ < ((reflectMember n B).card : ℝ)
    rw [reflect_card_on_ground (hGround hB)]
    exact hlarge B hB (fun h => hAc ((hmem hB).mpr h))
  obtain ⟨B,hB,hBl⟩ := hside
  obtain ⟨⟨hBF,hBc⟩,hBap⟩ := mem_filter.mp hB |>.imp mem_filter.mp id
  have hside' : ∃ B ∈ apAvoiders G cr, ∀ x ∈ B, cr < x := by
    refine ⟨f B,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_image_of_mem _ hBF,
      fun h => hBc ((hmem hBF).mp h)⟩,reflection_preserves_AP (hGround hBF) hBap⟩,?_⟩
    intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    have hlt := hBl x hx
    have hcn := (mem_Icc.mp hc).2
    change reflectPoint n c < reflectPoint n x
    unfold reflectPoint
    omega
  have hsize' : n.choose 2+2 ≤ G.card := by rwa [hG]
  have h := actual_right_sided_avoider_budget hn (reflected_admissible hF) hcr hsize'
    hlarge' hExc' hside'
  rwa [havoid,card_image_of_injOn (hinj.mono (fun _ h => (mem_filter.mp h).1))] at h

theorem actual_mixed_avoider_budget {n c : ℕ} {F : Finset (Finset ℕ)}
    (hn : 1220000 ≤ n) (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hsize : n.choose 2+2 ≤ F.card)
    (hlarge : ∀ A ∈ F, c ∉ A → (n : ℝ)/12 < (A.card : ℝ))
    (hExc : CenterExceptions n c F) :
    ((F.filter fun A => c ∉ A).card : ℝ) ≤ n*tailAvoiderRatio n (Real.log n) := by
  classical
  by_cases hright : ∃ B ∈ apAvoiders F c, ∀ x ∈ B, c < x
  · exact actual_right_sided_avoider_budget hn hF hc hsize hlarge hExc hright
  by_cases hleft : ∃ B ∈ apAvoiders F c, ∀ x ∈ B, x < c
  · exact reflection_avoider_budget hn hF hc hsize hlarge hExc hleft
  have hstraddle : ∀ B ∈ apAvoiders F c, (∃ x ∈ B, x < c) ∧ ∃ y ∈ B, c < y := by
    intro B hB
    have hBc := (mem_filter.mp (mem_filter.mp hB).1).2
    constructor
    · by_contra! h
      apply hright
      exact ⟨B,hB,fun x hx => lt_of_le_of_ne (h x hx) (fun e => hBc (e.symm ▸ hx))⟩
    · by_contra! h
      apply hleft
      exact ⟨B,hB,fun x hx => lt_of_le_of_ne (h x hx) (fun e => hBc (e ▸ hx))⟩
  exact refined_straddling_avoider_bound_from_large_avoiders hn hF hc hsize hlarge hstraddle
    (fun B hB => hExc B (mem_filter.mp (mem_filter.mp hB).1).1 (mem_filter.mp (mem_filter.mp hB).1).2)

#print axioms actual_mixed_avoider_budget

end Erdos272.Nonstarred
