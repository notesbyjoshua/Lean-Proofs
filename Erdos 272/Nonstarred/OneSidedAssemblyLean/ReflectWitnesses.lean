import Nonstarred.NearStarLean.Reflection
import Nonstarred.OneSidedAllocationLean.PrivateCatalogue

namespace Erdos272.Nonstarred

open Finset

theorem reflect_ground {n x : ℕ} (hx : x ∈ Icc 1 n) :
    reflectPoint n x ∈ Icc 1 n := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hx
  exact mem_Icc.mpr ⟨by dsimp [reflectPoint]; omega,by dsimp [reflectPoint]; omega⟩

theorem reflect_involutive_on_ground {n x : ℕ} (hx : x ∈ Icc 1 n) :
    reflectPoint n (reflectPoint n x) = x := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hx
  dsimp [reflectPoint]
  omega

theorem reflect_mem_iff_ground {n x : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n)
    (hx : x ∈ Icc 1 n) : reflectPoint n x ∈ reflectMember n A ↔ x ∈ A := by
  constructor
  · intro h
    obtain ⟨y,hy,he⟩ := mem_image.mp h
    have he' := congrArg (reflectPoint n) he
    rw [reflect_involutive_on_ground (hA hy),reflect_involutive_on_ground hx] at he'
    exact he' ▸ hy
  · exact fun h => mem_image.mpr ⟨x,h,rfl⟩

theorem reflect_card_on_ground {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n) :
    (reflectMember n A).card = A.card := by
  apply card_image_of_injOn
  intro x hx y hy he
  have he' := congrArg (reflectPoint n) he
  rwa [reflect_involutive_on_ground (hA hx),reflect_involutive_on_ground (hA hy)] at he'

theorem reflected_member_involutive {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n) :
    reflectMember n (reflectMember n A) = A := by
  unfold reflectMember
  rw [image_image]
  convert image_congr (s := A) (g := id) (fun x hx => reflect_involutive_on_ground (hA hx)) using 1
  simp

theorem reflect_hull_mem {n x y z t : ℕ} (hxy : x ≤ y) (hyz : y ≤ z) (hzn : z ≤ n)
    (ht : t ∈ tripleHull x y z) :
    reflectPoint n t ∈ tripleHull (reflectPoint n z) (reflectPoint n y) (reflectPoint n x) := by
  obtain ⟨hI,hD⟩ := mem_filter.mp ht
  obtain ⟨hxt,htz⟩ := mem_Icc.mp hI
  change (y-x).gcd (z-x) ∣ t-x at hD
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by dsimp [reflectPoint]; omega,
      by dsimp [reflectPoint]; omega⟩,?_⟩
  have h₁ : reflectPoint n y-reflectPoint n z = z-y := by dsimp [reflectPoint]; omega
  have h₂ : reflectPoint n x-reflectPoint n z = z-x := by dsimp [reflectPoint]; omega
  have h₃ : reflectPoint n t-reflectPoint n z = z-t := by dsimp [reflectPoint]; omega
  change (reflectPoint n y-reflectPoint n z).gcd (reflectPoint n x-reflectPoint n z) ∣
    reflectPoint n t-reflectPoint n z
  rw [h₁,h₂,h₃]
  have he : (z-y).gcd (z-x) = (y-x).gcd (z-x) := by
    have hh : (z-y)+(y-x) = z-x := by omega
    calc
      _ = (z-y).gcd ((y-x)+(z-y)) := by congr 1; omega
      _ = (z-y).gcd (y-x) := Nat.gcd_add_self_right _ _
      _ = (y-x).gcd (z-y) := Nat.gcd_comm _ _
      _ = _ := by rw [← hh,Nat.gcd_add_self_right]
  rw [he,show z-t = (z-x)-(t-x) by omega]
  exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) hD

theorem reflect_defective {n x y z : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Icc 1 n) (h : DefectiveTriple A x y z) :
    DefectiveTriple (reflectMember n A) (reflectPoint n z) (reflectPoint n y) (reflectPoint n x) := by
  obtain ⟨hxy,hyz,hx,hy,hz,hbad⟩ := h
  have hzn := (mem_Icc.mp (hA hz)).2
  refine ⟨by dsimp [reflectPoint]; omega,by dsimp [reflectPoint]; omega,
    mem_image_of_mem _ hz,mem_image_of_mem _ hy,mem_image_of_mem _ hx,?_⟩
  intro hall
  apply hbad
  intro t ht
  have hI := mem_Icc.mp (mem_filter.mp ht).1
  have htG : t ∈ Icc 1 n := mem_Icc.mpr ⟨(mem_Icc.mp (hA hx)).1.trans hI.1,hI.2.trans hzn⟩
  exact (reflect_mem_iff_ground hA htG).mp (hall (reflect_hull_mem hxy.le hyz.le hzn ht))

theorem reflect_hitting_witness {n c : ℕ} {A B : Finset ℕ}
    (hA : A ⊆ Icc 1 n) (h : hittingDefect A B c) :
    hittingDefect (reflectMember n A) (reflectMember n B) (reflectPoint n c) := by
  obtain ⟨x,y,z,hdef,hc,u,hu⟩ := h
  obtain ⟨huT,huB⟩ := mem_inter.mp hu
  have hT (t : ℕ) (ht : t ∈ ({x,y,z} : Finset ℕ)) :
      reflectPoint n t ∈ ({reflectPoint n z,reflectPoint n y,reflectPoint n x} : Finset ℕ) := by
    simp only [mem_insert,mem_singleton] at ht ⊢
    rcases ht with rfl | rfl | rfl <;> tauto
  exact ⟨_,_,_,reflect_defective hA hdef,hT c hc,reflectPoint n u,
    mem_inter.mpr ⟨hT u huT,mem_image_of_mem _ huB⟩⟩

#print axioms reflect_defective
#print axioms reflect_hitting_witness

end Erdos272.Nonstarred
