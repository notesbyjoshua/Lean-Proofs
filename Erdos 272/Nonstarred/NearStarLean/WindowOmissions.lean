import Nonstarred.NearStarLean.FewAvoiders
import Nonstarred.NearStarLean.RootedBudget

namespace Erdos272.Nonstarred

open Finset

def centeredFive (c d : ℕ) : Finset ℕ := {c-2*d,c-d,c,c+d,c+2*d}

theorem centeredFive_forbids_three {n c d : ℕ} {F : Finset (Finset ℕ)} {B : Finset ℕ}
    (hF : Admissible n F) (hd : 0 < d) (hc : 2*d ≤ c)
    (hW : centeredFive c d ∈ F) (hB : B ∈ F) (hcB : c ∉ B) :
    ¬ ((c-2*d ∈ B ∧ c-d ∈ B ∧ c+d ∈ B) ∨
       (c-2*d ∈ B ∧ c-d ∈ B ∧ c+2*d ∈ B) ∨
       (c-2*d ∈ B ∧ c+d ∈ B ∧ c+2*d ∈ B) ∨
       (c-d ∈ B ∧ c+d ∈ B ∧ c+2*d ∈ B)) := by
  have hne : centeredFive c d ≠ B := fun e => hcB (e ▸ (by simp [centeredFive] : c ∈ centeredFive c d))
  have hap := hF.1.1.2 _ hW _ hB hne
  have fill {x y z : ℕ}
      (hx : x ∈ centeredFive c d) (hy : y ∈ centeredFive c d) (hz : z ∈ centeredFive c d)
      (hxB : x ∈ B) (hyB : y ∈ B) (hzB : z ∈ B)
      (hxc : x ≤ c) (hcz : c ≤ z) (hg : Nat.gcd (y-x) (z-x) ∣ d)
      (hdx : d ∣ c-x) : False := by
    have hHull := tripleHull_subset_of_AP hap (mem_inter.mpr ⟨hx,hxB⟩)
      (mem_inter.mpr ⟨hy,hyB⟩) (mem_inter.mpr ⟨hz,hzB⟩)
    exact hcB (mem_inter.mp (hHull (mem_filter.mpr ⟨mem_Icc.mpr ⟨hxc,hcz⟩,dvd_trans hg hdx⟩))).2
  have ha : c-2*d ∈ centeredFive c d := by simp [centeredFive]
  have hb : c-d ∈ centeredFive c d := by simp [centeredFive]
  have he : c+d ∈ centeredFive c d := by simp [centeredFive]
  have hf : c+2*d ∈ centeredFive c d := by simp [centeredFive]
  have hx : (c-d)-(c-2*d) = d := by omega
  have h₂ : d ∣ c-(c-2*d) := ⟨2,by omega⟩
  have h₁ : d ∣ c-(c-d) := ⟨1,by omega⟩
  have hright {x : ℕ} (hx : x ≤ c) : Nat.gcd (c+d-x) (c+2*d-x) ∣ d := by
    have he : (c+2*d-x)-(c+d-x) = d := by omega
    calc
      Nat.gcd (c+d-x) (c+2*d-x) ∣ (c+2*d-x)-(c+d-x) :=
        Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      _ = d := he
  have hleft (z : ℕ) : Nat.gcd ((c-d)-(c-2*d)) (z-(c-2*d)) ∣ d := by
    calc
      Nat.gcd ((c-d)-(c-2*d)) (z-(c-2*d)) ∣ (c-d)-(c-2*d) := Nat.gcd_dvd_left _ _
      _ = d := hx
  rintro (⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩)
  · exact fill ha hb he h1 h2 h3 (by omega) (by omega) (hleft _) h₂
  · exact fill ha hb hf h1 h2 h3 (by omega) (by omega) (hleft _) h₂
  · exact fill ha he hf h1 h2 h3 (by omega) (by omega) (hright (by omega)) h₂
  · exact fill hb he hf h1 h2 h3 (by omega) (by omega) (hright (by omega)) h₁

def signPoint (c : ℕ) (s : SignedDistance) : ℕ :=
  if s.2 then c+s.1 else c-s.1

theorem centeredFive_omission_quota {n c d : ℕ} {F : Finset (Finset ℕ)} {B : Finset ℕ}
    {U : Finset SignedDistance} (hF : Admissible n F) (hd : 0 < d) (hc : 2*d ≤ c)
    (hW : centeredFive c d ∈ F) (hB : B ∈ F) (hcB : c ∉ B)
    (hU : ∀ s : Bool, ((d,s) ∈ U ↔ signPoint c (d,s) ∉ B) ∧
      ((2*d,s) ∈ U ↔ signPoint c (2*d,s) ∉ B)) :
    2 ≤ omittedAt U d + omittedAt U (2*d) := by
  classical
  let V : Finset SignedDistance := {(d,false),(d,true),(2*d,false),(2*d,true)}
  have hpart : U ∩ V = (U.filter fun x => x.1 = d) ∪ (U.filter fun x => x.1 = 2*d) := by
    ext x
    obtain ⟨k,s⟩ := x
    cases s <;> simp [V,Prod.ext_iff] <;> tauto
  have hdis : Disjoint (U.filter fun x => x.1 = d) (U.filter fun x => x.1 = 2*d) := by
    rw [disjoint_left]
    intro x hx hy
    have h₁ := (mem_filter.mp hx).2
    have h₂ := (mem_filter.mp hy).2
    omega
  have hcard : (U ∩ V).card = omittedAt U d + omittedAt U (2*d) := by
    rw [hpart,card_union_of_disjoint hdis]
    rfl
  have hnot := centeredFive_forbids_three hF hd hc hW hB hcB
  have h₁ := (hU false).1
  have h₂ := (hU true).1
  have h₃ := (hU false).2
  have h₄ := (hU true).2
  simp only [signPoint, Bool.false_eq_true, if_false, if_true, Bool.true_eq] at h₁ h₂ h₃ h₄
  have recover {x : SignedDistance} {y : ℕ} (hxy : x ∈ U ↔ y ∉ B) (hx : x ∉ U) : y ∈ B :=
    Classical.byContradiction (fun hy => hx (hxy.mpr hy))
  by_contra! hlt
  have hle : (U ∩ V).card ≤ 1 := by omega
  have aux {x y : SignedDistance} (hx : x ∈ U) (hy : y ∈ U)
      (hxV : x ∈ V) (hyV : y ∈ V) : x = y :=
    card_le_one.mp hle x (mem_inter.mpr ⟨hx,hxV⟩) y (mem_inter.mpr ⟨hy,hyV⟩)
  by_cases ha : (d,false) ∈ U
  · have hn₁ : (d,true) ∉ U := fun hh => by
      have := aux ha hh (by simp [V]) (by simp [V])
      simp at this
    have hn₂ : (2*d,false) ∉ U := fun hh => by
      have he := congrArg Prod.fst (aux ha hh (by simp [V]) (by simp [V]))
      dsimp at he
      omega
    have hn₃ : (2*d,true) ∉ U := fun hh => by
      have := aux ha hh (by simp [V]) (by simp [V])
      simp at this
    exact hnot (Or.inr (Or.inr (Or.inl ⟨recover h₃ hn₂,recover h₂ hn₁,recover h₄ hn₃⟩)))
  by_cases hb : (d,true) ∈ U
  · have hn₂ : (2*d,false) ∉ U := fun hh => by
      have := aux hb hh (by simp [V]) (by simp [V])
      simp at this
    have hn₃ : (2*d,true) ∉ U := fun hh => by
      have he := congrArg Prod.fst (aux hb hh (by simp [V]) (by simp [V]))
      dsimp at he
      omega
    exact hnot (Or.inr (Or.inl ⟨recover h₃ hn₂,recover h₁ ha,recover h₄ hn₃⟩))
  by_cases hcc : (2*d,false) ∈ U
  · have hn₃ : (2*d,true) ∉ U := fun hh => by
      have := aux hcc hh (by simp [V]) (by simp [V])
      simp at this
    exact hnot (Or.inr (Or.inr (Or.inr ⟨recover h₁ ha,recover h₂ hb,recover h₄ hn₃⟩)))
  · exact hnot (Or.inl ⟨recover h₃ hcc,recover h₁ ha,recover h₂ hb⟩)


def signCode (c x : ℕ) : SignedDistance :=
  if c < x then (x-c,true) else (c-x,false)

private theorem signPoint_code (c x : ℕ) : signPoint c (signCode c x) = x := by
  unfold signCode
  split <;> simp [signPoint] <;> omega

private theorem code_point {c d : ℕ} (hd : 0 < d) (hc : d ≤ c) (s : Bool) :
    signCode c (signPoint c (d,s)) = (d,s) := by
  cases s
  · have hn : ¬ c < c-d := by omega
    simp [signCode,signPoint,hn]
    omega
  · have hp : c < c+d := by omega
    simp [signCode,signPoint,hp]

theorem few_avoiders_from_centered_windows {n c : ℕ} {F : Finset (Finset ℕ)} {D : Finset ℕ}
    (hF : Admissible n F)
    (hD : ∀ d ∈ D, 0 < d ∧ centeredFive c d ∈ F)
    (hfew : (F.filter fun B => c ∉ B).card ≤ 3) :
    D.card + (F.filter fun B => c ∉ B).card ≤ (omittedPoints n F c).card+1 := by
  classical
  let G := F.filter fun B => c ∉ B
  let V := noncentralGround n c
  let O := omittedPoints n F c
  let encode : Finset ℕ → Finset SignedDistance := fun B => (V \ B).image (signCode c)
  have hi : Function.Injective (signCode c) := fun x y h =>
    (signPoint_code c x).symm.trans ((congrArg (signPoint c) h).trans (signPoint_code c y))
  have hsubV (B : Finset ℕ) (hB : B ∈ G) : B ⊆ V := by
    intro x hx
    obtain ⟨hB,hcB⟩ := mem_filter.mp hB
    exact mem_erase.mpr ⟨fun he => hcB (he ▸ hx),mem_Icc.mpr (hF.1.1.1 B hB x hx)⟩
  have hinj : Set.InjOn encode (↑G : Set (Finset ℕ)) := by
    intro A hA B hB he
    ext x
    constructor
    · intro hx
      by_contra hn
      have hy : signCode c x ∈ encode B := mem_image.mpr ⟨x,mem_sdiff.mpr ⟨hsubV A hA hx,hn⟩,rfl⟩
      rw [← he] at hy
      obtain ⟨y,hy,hey⟩ := mem_image.mp hy
      exact (mem_sdiff.mp hy).2 ((hi hey).symm ▸ hx)
    · intro hx
      by_contra hn
      have hy : signCode c x ∈ encode A := mem_image.mpr ⟨x,mem_sdiff.mpr ⟨hsubV B hB hx,hn⟩,rfl⟩
      rw [he] at hy
      obtain ⟨y,hy,hey⟩ := mem_image.mp hy
      exact (mem_sdiff.mp hy).2 ((hi hey).symm ▸ hx)
  have hnon : G.Nonempty := by
    obtain ⟨B,hB,hcB⟩ := hF.2 c
    exact ⟨B,mem_filter.mpr ⟨hB,hcB⟩⟩
  have hencode : (G.image encode).card = G.card := card_image_of_injOn hinj
  have hO : (O.image (signCode c)).card = O.card := card_image_of_injective _ hi
  have hb := few_avoider_omission_budget (D := D) (S := O.image (signCode c))
    (G := G.image encode) (fun d hd => (hD d hd).1) (hnon.image _) (by rw [hencode]; exact hfew) ?_ ?_
  · rw [hencode,hO] at hb
    exact hb
  · intro U hU x hx
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hU
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨(mem_sdiff.mp hy).1,B,
      (mem_filter.mp hB).1,(mem_filter.mp hB).2,(mem_sdiff.mp hy).2⟩,rfl⟩
  · intro U hU d hd
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hU
    obtain ⟨hBF,hBc⟩ := mem_filter.mp hB
    obtain ⟨hpos,hW⟩ := hD d hd
    have hleft : 1 ≤ c-2*d := (hF.1.1.1 _ hW _ (by simp [centeredFive])).1
    have hright : c+2*d ≤ n := (hF.1.1.1 _ hW _ (by simp [centeredFive])).2
    apply centeredFive_omission_quota hF hpos (by omega) hW hBF hBc
    have hmem {k : ℕ} (hk : 0 < k) (hk' : k ≤ 2*d) (s : Bool) :
        (k,s) ∈ encode B ↔ signPoint c (k,s) ∉ B := by
      have hx : signPoint c (k,s) ∈ V := by
        apply mem_erase.mpr
        cases s <;> simp [signPoint,mem_Icc] <;> omega
      constructor
      · intro h
        obtain ⟨x,hx',he⟩ := mem_image.mp h
        have he' := congrArg (signPoint c) he
        rw [signPoint_code] at he'
        exact he' ▸ (mem_sdiff.mp hx').2
      · intro h
        exact mem_image.mpr ⟨_,mem_sdiff.mpr ⟨hx,h⟩,code_point hk (by omega) s⟩
    exact fun s => ⟨hmem hpos (by omega) s,hmem (by omega) le_rfl s⟩

theorem few_avoider_cardinality_from_windows {n c : ℕ} {F : Finset (Finset ℕ)} {D : Finset ℕ}
    (hF : Admissible n F)
    (hD : ∀ d ∈ D, 0 < d ∧ centeredFive c d ∈ F)
    (hfew : (F.filter fun B => c ∉ B).card ≤ 3)
    (hroot : (rootedMembers F c).card + (omittedPoints n F c).card ≤ n.choose 2+D.card) :
    F.card ≤ n.choose 2+1 := by
  have h := few_avoiders_from_centered_windows hF hD hfew
  have hs : (rootedMembers F c).card+(F.filter fun B => c ∉ B).card = F.card :=
    filter_card_add_filter_neg_card_eq_card (fun B => c ∈ B)
  omega

#print axioms centeredFive_forbids_three
#print axioms centeredFive_omission_quota
#print axioms few_avoider_cardinality_from_windows

end Erdos272.Nonstarred
