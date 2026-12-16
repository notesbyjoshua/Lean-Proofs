import Nonstarred.RefinedTailLean.CenterSelection
import Nonstarred.NearStarLean.RefinedDeficit
import Nonstarred.RootedPackingLean.DefectiveCharges

namespace Erdos272.Nonstarred

open Finset

def hittingDefect (A B : Finset ℕ) (c : ℕ) : Prop :=
  ∃ x y z, DefectiveTriple A x y z ∧ c ∈ ({x,y,z} : Finset ℕ) ∧
    (({x,y,z} : Finset ℕ) ∩ B).Nonempty

theorem subfamily_rooted_hitting_catalogue {n c e : ℕ} {F G : Finset (Finset ℕ)} {B : Finset ℕ}
    (hF : Admissible n F) (hBc : c ∉ B) (hG : G ⊆ rootedMembers (crookedMembers F) c)
    (hE : ∃ E : Finset (Finset ℕ), E.card ≤ e ∧
      ∀ A ∈ G, A ∉ E → hittingDefect A B c) :
    ∃ Z ⊆ G,
      (G \ Z).card ≤ e ∧
      ∃ pair : Finset ℕ → Finset ℕ,
        (∀ A ∈ Z, pair A ∈ (noncentralGround n c).powersetCard 2 ∧
          (pair A∩B).Nonempty ∧ ¬ CoveredByRootedAP F c (pair A)) ∧
        Set.InjOn pair (↑Z : Set (Finset ℕ)) := by
  classical
  obtain ⟨E,hE,hgood⟩ := hE
  let Z := G \ E
  have hZ : Z ⊆ G := sdiff_subset
  have hsub : G \ Z ⊆ E := by
    intro A hA
    obtain ⟨hG,hNZ⟩ := mem_sdiff.mp hA
    by_cases hAE : A ∈ E
    · exact hAE
    exact (hNZ (mem_sdiff.mpr ⟨hG,hAE⟩)).elim
  have hgood' : ∀ A ∈ Z, ∃ x y z, DefectiveTriple A x y z ∧
      c ∈ ({x,y,z} : Finset ℕ) ∧ (({x,y,z} : Finset ℕ) ∩ B).Nonempty := by
    intro A hA
    exact hgood A (mem_sdiff.mp hA).1 (mem_sdiff.mp hA).2
  have hex : ∀ A, ∃ S : Finset ℕ, A ∈ Z →
      (S ∈ (noncentralGround n c).powersetCard 2 ∧ (S∩B).Nonempty) ∧
      ∃ x y z, DefectiveTriple A x y z ∧ insert c S = {x,y,z} := by
    intro A
    by_cases hA : A ∈ Z
    · obtain ⟨x,y,z,hdef,hcT,hmeet⟩ := hgood' A hA
      let T : Finset ℕ := {x,y,z}
      have hTF : T ⊆ A := by
        intro u hu
        simp only [T,mem_insert,mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact hdef.2.2.1
        · exact hdef.2.2.2.1
        · exact hdef.2.2.2.2.1
      have hcard : T.card = 3 := by
        dsimp [T]
        rw [card_insert_of_not_mem (by simp [hdef.1.ne,(hdef.1.trans hdef.2.1).ne]),
          card_pair hdef.2.1.ne]
      have hAF : A ∈ F := (mem_filter.mp (mem_filter.mp (hG (hZ hA))).1).1
      refine ⟨T.erase c,fun _ => ⟨⟨mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩,x,y,z,hdef,insert_erase hcT⟩⟩
      · intro u hu
        exact mem_erase.mpr ⟨(mem_erase.mp hu).1,mem_Icc.mpr
          (hF.1.1.1 A hAF u (hTF (mem_erase.mp hu).2))⟩
      · rw [card_erase_of_mem hcT,hcard]
      · obtain ⟨u,hu⟩ := hmeet
        obtain ⟨huT,huB⟩ := mem_inter.mp hu
        exact ⟨u,mem_inter.mpr ⟨mem_erase.mpr ⟨fun he => hBc (he ▸ huB),huT⟩,huB⟩⟩
    · exact ⟨∅,fun h => (hA h).elim⟩
  choose pair hp using hex
  refine ⟨Z,hZ,(card_le_card hsub).trans hE,pair,?_,?_⟩
  · intro A hA
    obtain ⟨⟨hg,hhit⟩,x,y,z,hdef,hT⟩ := hp A hA
    refine ⟨hg,hhit,?_⟩
    rintro ⟨D,hD,hAP,hsub⟩
    have hAF : A ∈ F := (mem_filter.mp (mem_filter.mp (hG (hZ hA))).1).1
    have hne : A ≠ D := fun he => (mem_filter.mp (mem_filter.mp (hG (hZ hA))).1).2 (he.symm ▸ hAP)
    rw [hT] at hsub
    exact defectiveTriple_private hF.1.1 hAF hD hne hdef
      ⟨hsub (by simp),hsub (by simp),hsub (by simp)⟩
  · intro A hA D hD he
    by_cases hne : A = D
    · exact hne
    exfalso
    have hAF : A ∈ F := (mem_filter.mp (mem_filter.mp (hG (hZ hA))).1).1
    have hDF : D ∈ F := (mem_filter.mp (mem_filter.mp (hG (hZ hD))).1).1
    obtain ⟨x,y,z,hdef,hT⟩ := (hp A hA).2
    obtain ⟨u,v,w,hd',hT'⟩ := (hp D hD).2
    have hsubD : ({u,v,w} : Finset ℕ) ⊆ D := by
      intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact hd'.2.2.1
      · exact hd'.2.2.2.1
      · exact hd'.2.2.2.2.1
    change pair A = pair D at he
    have hxyz : ({x,y,z} : Finset ℕ) = {u,v,w} :=
      hT.symm.trans ((congrArg (insert c) he).trans hT')
    exact defectiveTriple_private hF.1.1 hAF hDF hne hdef
      ⟨hsubD (hxyz ▸ by simp),hsubD (hxyz ▸ by simp),hsubD (hxyz ▸ by simp)⟩

theorem actual_rooted_hitting_catalogue {n c e : ℕ} {F : Finset (Finset ℕ)} {B : Finset ℕ}
    (hF : Admissible n F) (hBc : c ∉ B)
    (hE : ∃ E : Finset (Finset ℕ), E.card ≤ e ∧
      ∀ A ∈ rootedMembers (crookedMembers F) c, A ∉ E → hittingDefect A B c) :
    ∃ Z ⊆ rootedMembers (crookedMembers F) c,
      ((rootedMembers (crookedMembers F) c) \ Z).card ≤ e ∧
      ∃ pair : Finset ℕ → Finset ℕ,
        (∀ A ∈ Z, pair A ∈ (noncentralGround n c).powersetCard 2 ∧
          (pair A∩B).Nonempty ∧ ¬ CoveredByRootedAP F c (pair A)) ∧
        Set.InjOn pair (↑Z : Set (Finset ℕ)) :=
  subfamily_rooted_hitting_catalogue hF hBc (fun _ h => h) hE

theorem actual_rooted_hit_count {n c e : ℕ} {F : Finset (Finset ℕ)} {B : Finset ℕ}
    (hF : Admissible n F) (hc : c ∈ Icc 1 n) (hBF : B ∈ F) (hBc : c ∉ B)
    (hE : ∃ E : Finset (Finset ℕ), E.card ≤ e ∧
      ∀ A ∈ rootedMembers (crookedMembers F) c, A ∉ E → hittingDefect A B c) :
    (rootedMembers (crookedMembers F) c).card + (n-1-B.card).choose 2 ≤
      (n-1).choose 2+e := by
  obtain ⟨Z,hZ,he,pair,hpair,hinj⟩ := actual_rooted_hitting_catalogue hF hBc hE
  have hB : B ⊆ noncentralGround n c := by
    intro x hx
    exact mem_erase.mpr ⟨fun he => hBc (he ▸ hx),mem_Icc.mpr (hF.1.1.1 B hBF x hx)⟩
  exact rooted_hit_slot_count hc hB hZ he pair (fun A hA => ⟨(hpair A hA).1,(hpair A hA).2.1⟩) hinj

#print axioms actual_rooted_hitting_catalogue
#print axioms actual_rooted_hit_count

end Erdos272.Nonstarred
