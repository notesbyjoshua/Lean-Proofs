import Nonstarred.NearStarLean.NearStar

namespace Erdos272.Nonstarred

open Finset

def reflectPoint (n x : ℕ) : ℕ := n+1-x

def reflectMember (n : ℕ) (A : Finset ℕ) : Finset ℕ := A.image (reflectPoint n)

private theorem reflectPoint_ground {n x : ℕ} (hx : x ∈ Icc 1 n) :
    reflectPoint n x ∈ Icc 1 n := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hx
  exact mem_Icc.mpr ⟨by dsimp [reflectPoint]; omega,by dsimp [reflectPoint]; omega⟩

private theorem reflectPoint_involutive {n x : ℕ} (hx : x ∈ Icc 1 n) :
    reflectPoint n (reflectPoint n x) = x := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hx
  dsimp [reflectPoint]
  omega

private theorem reflectMember_mem {n x : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n)
    (hx : x ∈ Icc 1 n) : reflectPoint n x ∈ reflectMember n A ↔ x ∈ A := by
  constructor
  · intro hm
    obtain ⟨y,hy,he⟩ := mem_image.mp hm
    have he' := congrArg (reflectPoint n) he
    rw [reflectPoint_involutive (hA hy),reflectPoint_involutive hx] at he'
    exact he' ▸ hy
  · intro h
    exact mem_image.mpr ⟨x,h,rfl⟩

private theorem reflectMember_card {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n) :
    (reflectMember n A).card = A.card := by
  apply card_image_of_injOn
  intro x hx y hy he
  have he' := congrArg (reflectPoint n) he
  rwa [reflectPoint_involutive (hA hx),reflectPoint_involutive (hA hy)] at he'

private theorem reflectMember_inter {n : ℕ} {A B : Finset ℕ}
    (hA : A ⊆ Icc 1 n) (hB : B ⊆ Icc 1 n) :
    reflectMember n (A ∩ B) = reflectMember n A ∩ reflectMember n B := by
  ext x
  constructor
  · intro hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact mem_inter.mpr ⟨mem_image.mpr ⟨a,(mem_inter.mp ha).1,rfl⟩,
      mem_image.mpr ⟨a,(mem_inter.mp ha).2,rfl⟩⟩
  · intro hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (mem_inter.mp hx).1
    exact mem_image.mpr ⟨a,mem_inter.mpr ⟨ha,
      (reflectMember_mem hB (hA ha)).mp (mem_inter.mp hx).2⟩,rfl⟩

theorem reflection_preserves_AP {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n)
    (hap : NonemptyAP A) : NonemptyAP (reflectMember n A) := by
  obtain ⟨a,d,k,hd,hk,h⟩ := hap
  have hu : a+(k-1)*d ≤ n := (mem_Icc.mp (hA
    ((h _).mpr ⟨k-1,by omega,rfl⟩))).2
  refine ⟨n+1-(a+(k-1)*d),d,k,hd,hk,?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨y,hy,hxy⟩ := mem_image.mp hx
    obtain ⟨i,hi,rfl⟩ := (h y).mp hy
    refine ⟨k-1-i,by omega,?_⟩
    have hj : (k-1-i)*d + i*d = (k-1)*d := by
      rw [← Nat.add_mul]
      congr 1
      omega
    dsimp [reflectPoint] at hxy
    omega
  · rintro ⟨i,hi,rfl⟩
    refine mem_image.mpr ⟨a+(k-1-i)*d,(h _).mpr ⟨k-1-i,by omega,rfl⟩,?_⟩
    have hj : (k-1-i)*d + i*d = (k-1)*d := by
      rw [← Nat.add_mul]
      congr 1
      omega
    dsimp [reflectPoint]
    omega

private theorem family_ground {n : ℕ} {F : Finset (Finset ℕ)} (hF : Admissible n F)
    {A : Finset ℕ} (hA : A ∈ F) : A ⊆ Icc 1 n :=
  fun x hx => mem_Icc.mpr (hF.1.1.1 A hA x hx)

theorem reflected_admissible {n : ℕ} {F : Finset (Finset ℕ)} (hF : Admissible n F) :
    Admissible n (F.image (reflectMember n)) := by
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro A hA x hx
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact mem_Icc.mp (reflectPoint_ground (family_ground hF hB hy))
  · intro A hA B hB hne
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hA
    obtain ⟨V,hV,rfl⟩ := mem_image.mp hB
    have hUV : U ≠ V := fun he => hne (congrArg (reflectMember n) he)
    have hu := family_ground hF hU
    have hv := family_ground hF hV
    rw [← reflectMember_inter hu hv]
    exact reflection_preserves_AP (fun x hx => hu (mem_inter.mp hx).1) (hF.1.1.2 _ hU _ hV hUV)
  · intro A hA
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
    exact nonempty_iff_ne_empty.mp ((nonempty_iff_ne_empty.mpr (hF.1.2 B hB)).image _)
  · intro x
    by_cases hx : x ∈ Icc 1 n
    · obtain ⟨A,hA,hxA⟩ := hF.2 (reflectPoint n x)
      refine ⟨_,mem_image_of_mem _ hA,?_⟩
      have he := reflectMember_mem (family_ground hF hA) (reflectPoint_ground hx)
      rw [reflectPoint_involutive hx] at he
      exact fun h => hxA (he.mp h)
    · obtain ⟨A,hA,_⟩ := hF.2 x
      refine ⟨_,mem_image_of_mem _ hA,?_⟩
      intro hm
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hm
      exact hx (reflectPoint_ground (family_ground hF hA hy))

private theorem reflectMember_injOn {n : ℕ} {F : Finset (Finset ℕ)} (hF : Admissible n F) :
    Set.InjOn (reflectMember n) (↑F : Set (Finset ℕ)) := by
  intro A hA B hB he
  ext x
  by_cases hx : x ∈ Icc 1 n
  · rw [← reflectMember_mem (family_ground hF hA) hx, ← reflectMember_mem (family_ground hF hB) hx,he]
  · exact ⟨fun h => (hx (family_ground hF hA h)).elim,fun h => (hx (family_ground hF hB h)).elim⟩

theorem nearStar_bound {n c h : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F) (hc : c ∈ Icc 1 n) (hh : 1 ≤ h) (hn : 10*h ≤ 3*n+2)
    (hsize : ∀ B ∈ F, c ∉ B → n ≤ B.card+h) :
    F.card ≤ n.choose 2+1 := by
  by_cases hfew : (F.filter fun B => c ∉ B).card ≤ 3
  · exact few_avoider_bound hF hc hfew
  have hhn : h ≤ n := by have := (mem_Icc.mp hc).1; have := (mem_Icc.mp hc).2; omega
  obtain ⟨a,b,hab,hcore⟩ := admissible_nearStar_core hF hc hn (by omega) hsize
  have hz : ∀ B ∈ F, c ∉ B → a ∈ B := (hcore a).mpr (mem_Icc.mpr ⟨le_rfl,hab⟩)
  have hac : a ≠ c := by
    obtain ⟨B,hB,hBc⟩ := hF.2 c
    exact fun he => hBc (he ▸ hz B hB hBc)
  rcases lt_or_gt_of_ne hac with hleft | hright
  · let F' := F.image (reflectMember n)
    let c' := reflectPoint n c
    let z' := reflectPoint n a
    have hF' : Admissible n F' := reflected_admissible hF
    have hc' : c' ∈ Icc 1 n := reflectPoint_ground hc
    have hca : c' < z' := by
      have hcn := (mem_Icc.mp hc).2
      dsimp [c',z',reflectPoint]
      omega
    have hcar : F'.card = F.card := card_image_of_injOn (reflectMember_injOn hF)
    have hG' : (F'.filter fun B => c' ∉ B).card = (F.filter fun B => c ∉ B).card := by
      have he : F'.filter (fun B => c' ∉ B) =
          (F.filter fun B => c ∉ B).image (reflectMember n) := by
        ext B
        constructor
        · intro hB
          obtain ⟨hBF,hBc⟩ := mem_filter.mp hB
          obtain ⟨A,hA,rfl⟩ := mem_image.mp hBF
          exact mem_image.mpr ⟨A,mem_filter.mpr ⟨hA,fun h =>
            hBc ((reflectMember_mem (family_ground hF hA) hc).mpr h)⟩,rfl⟩
        · intro hB
          obtain ⟨A,hA,rfl⟩ := mem_image.mp hB
          obtain ⟨hAF,hAc⟩ := mem_filter.mp hA
          exact mem_filter.mpr ⟨mem_image_of_mem _ hAF,fun h =>
            hAc ((reflectMember_mem (family_ground hF hAF) hc).mp h)⟩
      rw [he,card_image_of_injOn]
      exact (reflectMember_injOn hF).mono (filter_subset _ _)
    have hsize' : ∀ B ∈ F', c' ∉ B → n ≤ B.card+h := by
      intro B hB hBc
      obtain ⟨A,hA,rfl⟩ := mem_image.mp hB
      rw [reflectMember_card (family_ground hF hA)]
      exact hsize A hA (fun h => hBc ((reflectMember_mem (family_ground hF hA) hc).mpr h))
    have hcore' : ∀ B ∈ F', c' ∉ B → z' ∈ B := by
      intro B hB hBc
      obtain ⟨A,hA,rfl⟩ := mem_image.mp hB
      exact mem_image_of_mem _ (hz A hA (fun h => hBc ((reflectMember_mem (family_ground hF hA) hc).mpr h)))
    have hh' := nearStar_of_right_core hF' hc' hhn hn (by omega) hsize' hca hcore'
    rwa [hcar] at hh'
  · exact nearStar_of_right_core hF hc hhn hn (by omega) hsize hright hz

#print axioms nearStar_bound

end Erdos272.Nonstarred
