import Nonstarred.OneSidedAllocationLean.PrivateCatalogue
import Nonstarred.InducedPaths.Gap

namespace Erdos272.Nonstarred

open Finset

theorem preferred_pair_not_defective {n c L R x y a b : ℕ} {A : Finset ℕ}
    (hmin : ∀ q ∈ oneSidedEligible A c L R,
      oneSidedPriority n L R x y ≤ oneSidedPriority n L R q.1 q.2)
    (hdel : ∀ u v, RootPairDefect A c u v →
      u ≠ L ∧ v ≠ L ∧ u ≠ R ∧ v ≠ R)
    (hL : L < b) (hlt : oneSidedPriority n L R a b < oneSidedPriority n L R x y) :
    ¬ RootPairDefect A c a b := by
  classical
  intro h
  obtain ⟨haL,hbL,haR,hbR⟩ := hdel a b h
  have ha := root_pair_defect_subset h (show a ∈ ({c,a,b} : Finset ℕ) by simp)
  have hb := root_pair_defect_subset h (show b ∈ ({c,a,b} : Finset ℕ) by simp)
  have hp : (a,b) ∈ oneSidedEligible A c L R :=
    mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,h,hL,haL,hbL,haR,hbR⟩
  exact (not_lt_of_ge (hmin _ hp)) hlt

private theorem cross_pair_preferred_to_outside {n L R x y a b : ℕ}
    (hLR : L ≤ R) (hx : R < x) (hy : R < y) (ha : a ≤ R)
    (hRb : R < b) (hb : b ≤ n) :
    oneSidedPriority n L R a b < oneSidedPriority n L R x y := by
  unfold oneSidedPriority
  simp only [show ¬ x ≤ R by omega,show ¬ y ≤ R by omega,show ¬ x ≤ L by omega,
    show ¬ b ≤ R by omega,false_and,or_false,if_false]
  by_cases h : a ≤ L
  · simp [h,show ¬ L < a by omega]
    omega
  · simp [h,show L < a by omega,ha]
    omega

private theorem ordered_root_defect_hull {A : Finset ℕ} {c a b : ℕ}
    (hc : c ∈ A) (ha : a ∈ A) (hb : b ∈ A) (hab : a < b) (hcb : c < b)
    (hne : a ≠ c) (h : ¬ RootPairDefect A c a b) :
    tripleHull (min c a) (max c a) b ⊆ A := by
  have he : ({c,a,b} : Finset ℕ) = {min c a,max c a,b} := by
    rcases le_total c a with hle | hle
    · simp [min_eq_left hle,max_eq_right hle]
    · simp [min_eq_right hle,max_eq_left hle,insert_comm]
  have hg : min c a < max c a := by omega
  have hg' : max c a < b := by omega
  have h₁ : min c a ∈ A := by
    rcases le_total c a with hle | hle
    · rwa [min_eq_left hle]
    · rwa [min_eq_right hle]
  have h₂ : max c a ∈ A := by
    rcases le_total c a with hle | hle
    · rwa [max_eq_right hle]
    · rwa [max_eq_left hle]
  by_contra hh
  exact h ⟨hab,_,_,_,⟨hg,hg',h₁,h₂,hb,hh⟩,he⟩

theorem selected_pair_not_both_outside {n c L R x y : ℕ} {A B : Finset ℕ}
    (hLR : L ≤ R) (hcR : c ≤ R) (hcB : c ∉ B)
    (hB : ∀ b ∈ B, b ≤ R) (hmeet : (A ∩ B).Nonempty)
    (hG : A ⊆ Icc 1 n) (hdef : RootPairDefect A c x y)
    (hmin : ∀ q ∈ oneSidedEligible A c L R,
      oneSidedPriority n L R x y ≤ oneSidedPriority n L R q.1 q.2)
    (hdel : ∀ u v, RootPairDefect A c u v →
      u ≠ L ∧ v ≠ L ∧ u ≠ R ∧ v ≠ R) :
    x ≤ R := by
  by_contra! hx
  have hxy := hdef.1
  have hy : R < y := hx.trans hxy
  have hc : c ∈ A := root_pair_defect_subset hdef (by simp)
  have hxA : x ∈ A := root_pair_defect_subset hdef (by simp)
  have hyA : y ∈ A := root_pair_defect_subset hdef (by simp)
  obtain ⟨b,hb⟩ := hmeet
  obtain ⟨hbA,hbB⟩ := mem_inter.mp hb
  let V := A.filter fun z => z ≤ R ∧ z ≠ c
  have hV : V.Nonempty :=
    ⟨b,mem_filter.mpr ⟨hbA,hB b hbB,fun he => hcB (he ▸ hbB)⟩⟩
  obtain ⟨z,hz,hclose⟩ := exists_min_image V (fun z => (z-c)+(c-z)) hV
  obtain ⟨hzA,hzR,hzne⟩ := mem_filter.mp hz
  have hgap : ∀ t ∈ A, min c z < t → t < max c z → False := by
    intro t ht h₁ h₂
    have htV : t ∈ V := mem_filter.mpr ⟨ht,by omega,by omega⟩
    have ht' := hclose t htV
    omega
  have hHull (v : ℕ) (hAv : v ∈ A) (hv : R < v) :
      tripleHull (min c z) (max c z) v ⊆ A := by
    have hr := cross_pair_preferred_to_outside hLR hx hy hzR hv (mem_Icc.mp (hG hAv)).2
    exact ordered_root_defect_hull hc hzA hAv (by omega) (by omega) hzne
      (preferred_pair_not_defective hmin hdel (by omega) hr)
  let a := min c z
  let b' := max c z
  let d := b'-a
  have hd : 0 < d := by dsimp [d,b',a]; omega
  have hdvd (v : ℕ) (hv : R < v) (hvA : v ∈ A) : d ∣ v-a := by
    have he := right_gap_hull_step (show a < b' by dsimp [a,b']; omega)
      (show b' < v by dsimp [b']; omega) hgap (hHull v hvA hv)
    change Nat.gcd (b'-a) (v-a) = d at he
    exact he ▸ Nat.gcd_dvd_right (b'-a) (v-a)
  have hcdiv : d ∣ c-a := by
    rcases le_total c z with hcz | hzc
    · dsimp [a]
      rw [min_eq_left hcz,Nat.sub_self]
      exact dvd_zero _
    · have he : c-a = d := by simp [a,b',d,min_eq_right hzc,max_eq_left hzc]
      exact he ▸ dvd_rfl
  have hdx : d ∣ x-c := by
    have he : (x-a)-(c-a) = x-c := by dsimp [a]; omega
    exact he ▸ Nat.dvd_sub (hdvd x hx hxA) hcdiv
  have hdy : d ∣ y-c := by
    have he : (y-a)-(c-a) = y-c := by dsimp [a]; omega
    exact he ▸ Nat.dvd_sub (hdvd y hy hyA) hcdiv
  have hin : tripleHull c x y ⊆ A := by
    intro t ht
    obtain ⟨htI,htd⟩ := mem_filter.mp ht
    obtain ⟨hct,hty⟩ := mem_Icc.mp htI
    have hv := (Nat.dvd_gcd hdx hdy).trans htd
    have he : (c-a)+(t-c) = t-a := by dsimp [a]; omega
    have hgd := right_gap_hull_step (show a < b' by dsimp [a,b']; omega)
      (show b' < y by dsimp [b']; omega) hgap (hHull y hyA hy)
    apply hHull y hyA hy
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by change min c z ≤ t; omega,hty⟩,?_⟩
    change (Nat.gcd (b'-a) (y-a)) ∣ t-a
    rw [hgd]
    exact he ▸ Nat.dvd_add hcdiv hv
  obtain ⟨_,u,v,w,hD,hT⟩ := hdef
  have hs : u = c ∧ v = x ∧ w = y := by
    have hlu : u ∈ ({c,x,y} : Finset ℕ) := hT.symm ▸ (by simp : u ∈ ({u,v,w} : Finset ℕ))
    have hlv : v ∈ ({c,x,y} : Finset ℕ) := hT.symm ▸ (by simp : v ∈ ({u,v,w} : Finset ℕ))
    have hlw : w ∈ ({c,x,y} : Finset ℕ) := hT.symm ▸ (by simp : w ∈ ({u,v,w} : Finset ℕ))
    simp only [mem_insert,mem_singleton] at hlu hlv hlw
    have := hD.1
    have := hD.2.1
    omega
  obtain ⟨rfl,rfl,rfl⟩ := hs
  exact hD.2.2.2.2.2 hin

#print axioms selected_pair_not_both_outside

end Erdos272.Nonstarred
