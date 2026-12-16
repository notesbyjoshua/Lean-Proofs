import Nonstarred.NearStarLean.Geometry
import Nonstarred.NearStarLean.Reserved

namespace Erdos272.Nonstarred

open Finset

def IsIntervalMember (B : Finset ℕ) : Prop := ∃ a b, B = Icc a b

noncomputable def crookedAvoiders (F : Finset (Finset ℕ)) (c : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (F.filter fun B => c ∉ B).filter fun B => ¬ IsIntervalMember B

def intervalFringe (a l r b : ℕ) : Finset ℕ := Ico a l ∪ Ioc r b

theorem intervalFringe_card {a l r b : ℕ} (hlr : l ≤ r) :
    (intervalFringe a l r b).card = (l-a)+(b-r) := by
  have hd : Disjoint (Ico a l) (Ioc r b) := by
    rw [disjoint_left]
    intro x hx hy
    have h₁ := (mem_Ico.mp hx).2
    have h₂ := (mem_Ioc.mp hy).1
    omega
  rw [intervalFringe,card_union_of_disjoint hd,Nat.card_Ico,Nat.card_Ioc]

theorem crooked_avoider_private_charges {n c z : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F) (hG : 2 ≤ (F.filter fun B => c ∉ B).card)
    (hcore : ∀ B ∈ F, c ∉ B → z ∈ B)
    (hinterval : ∀ A ∈ F, c ∉ A → ∀ B ∈ F, c ∉ B →
      A ≠ B → IsIntervalMember (A ∩ B)) :
    ∃ X ⊆ omittedPoints n F c, X.card = (crookedAvoiders F c).card ∧
      ∀ x ∈ X, ∃ A ∈ crookedAvoiders F c, x ∈ A ∧
        ∀ B ∈ F, c ∉ B → x ∈ B → B = A := by
  classical
  let G := F.filter fun B => c ∉ B
  let Z := crookedAvoiders F c
  have hchoose (A : Finset ℕ) (hA : A ∈ Z) :
      ∃ x ∈ A, ¬ Icc (min z x) (max z x) ⊆ A := by
    obtain ⟨hAG,hnot⟩ := mem_filter.mp hA
    obtain ⟨hAF,hcA⟩ := mem_filter.mp hAG
    have hz := hcore A hAF hcA
    by_contra! hfill
    have hne : A.Nonempty := ⟨z,hz⟩
    let lo := A.min' hne
    let hi := A.max' hne
    have hlo : lo ∈ A := min'_mem _ _
    have hhi : hi ∈ A := max'_mem _ _
    have h₁ : lo ≤ z := min'_le _ _ hz
    have h₂ : z ≤ hi := le_max' _ _ hz
    apply hnot
    refine ⟨lo,hi,?_⟩
    ext x
    constructor
    · intro hx
      exact mem_Icc.mpr ⟨min'_le _ _ hx,le_max' _ _ hx⟩
    · intro hx
      obtain ⟨hl,hr⟩ := mem_Icc.mp hx
      by_cases h : x ≤ z
      · apply hfill lo hlo
        rw [min_eq_right h₁,max_eq_left h₁]
        exact mem_Icc.mpr ⟨hl,h⟩
      · apply hfill hi hhi
        rw [min_eq_left h₂,max_eq_right h₂]
        exact mem_Icc.mpr ⟨by omega,hr⟩
  have hall : ∀ A : Finset ℕ, ∃ x, A ∈ Z → x ∈ A ∧
      ¬ Icc (min z x) (max z x) ⊆ A := by
    intro A
    by_cases hA : A ∈ Z
    · obtain ⟨x,hx,hn⟩ := hchoose A hA
      exact ⟨x,fun _ => ⟨hx,hn⟩⟩
    · exact ⟨0,fun h => (hA h).elim⟩
  choose point hpoint using hall
  have owner {A : Finset ℕ} (hA : A ∈ Z) {B : Finset ℕ}
      (hB : B ∈ G) (hx : point A ∈ B) : B = A := by
    obtain ⟨hAF,hcA⟩ := mem_filter.mp (mem_filter.mp hA).1
    obtain ⟨hBF,hcB⟩ := mem_filter.mp hB
    by_contra hne
    exact private_outside_core_interval (z := z)
      (mem_inter.mpr ⟨hcore A hAF hcA,hcore B hBF hcB⟩)
      (hpoint A hA).1 (hinterval A hAF hcA B hBF hcB (Ne.symm hne))
      (hpoint A hA).2 hx
  refine ⟨Z.image point, ?_, card_image_of_injOn ?_, ?_⟩
  · intro x hx
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hx
    have hAG := (mem_filter.mp hA).1
    obtain ⟨hAF,hcA⟩ := mem_filter.mp hAG
    have hxA := (hpoint A hA).1
    have hex : ∃ B ∈ G, B ≠ A := by
      by_contra hnone
      have hsub : G ⊆ {A} := by
        intro B hB
        apply mem_singleton.mpr
        by_contra hn
        exact hnone (Exists.intro B ⟨hB,hn⟩)
      have hh := card_le_card hsub
      rw [card_singleton] at hh
      change 2 ≤ G.card at hG
      omega
    obtain ⟨B,hB,hne⟩ := hex
    exact mem_filter.mpr ⟨mem_erase.mpr
      ⟨fun he => hcA (he ▸ hxA),mem_Icc.mpr (hF.1.1.1 A hAF _ hxA)⟩,
      B,(mem_filter.mp hB).1,(mem_filter.mp hB).2,fun h => hne (owner hA hB h)⟩
  · intro A hA B hB he
    change point A = point B at he
    exact (owner hA (mem_filter.mp hB).1 (he.symm ▸ (hpoint B hB).1)).symm
  · intro x hx
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hx
    exact ⟨A,hA,(hpoint A hA).1,fun B hB hcB hxB =>
      owner hA (mem_filter.mpr ⟨hB,hcB⟩) hxB⟩

theorem fringe_covered_and_omitted {n c a l r b : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F) (hca : c < a) (hlr : l ≤ r)
    (hA : ∃ q, r ≤ q ∧ Icc a q ∈ F)
    (hB : ∃ p, p ≤ l ∧ a ≤ p ∧ Icc p b ∈ F)
    (hL : ∃ q, Icc l q ∈ F) (haL : a ≤ l)
    (hR : ∃ p, a ≤ p ∧ Icc p r ∈ F) :
    ∀ x ∈ intervalFringe a l r b, x ∈ omittedPoints n F c ∧
      ∃ B ∈ F, c ∉ B ∧ IsIntervalMember B ∧ x ∈ B := by
  obtain ⟨q,hq,hAF⟩ := hA
  obtain ⟨p,hp,hpa,hBF⟩ := hB
  obtain ⟨q',hLF⟩ := hL
  obtain ⟨p',hp'a,hRF⟩ := hR
  intro x hx
  have done {A B : Finset ℕ} (hAF : A ∈ F) (hBF : B ∈ F)
      (hcB : c ∉ B) (hxB : x ∈ B) (hInt : IsIntervalMember B)
      (hcA : c ∉ A) (hxA : x ∉ A) :
      x ∈ omittedPoints n F c ∧ ∃ B ∈ F, c ∉ B ∧ IsIntervalMember B ∧ x ∈ B :=
    ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨fun he => hcB (he ▸ hxB),
      mem_Icc.mpr (hF.1.1.1 B hBF x hxB)⟩,A,hAF,hcA,hxA⟩,
      B,hBF,hcB,hInt,hxB⟩
  rcases mem_union.mp hx with hx | hx
  · obtain ⟨hxa,hxl⟩ := mem_Ico.mp hx
    exact done hLF hAF (by simp [mem_Icc]; omega)
      (mem_Icc.mpr ⟨hxa,by omega⟩) ⟨a,q,rfl⟩
      (by simp [mem_Icc]; omega) (by simp [mem_Icc]; omega)
  · obtain ⟨hxr,hxb⟩ := mem_Ioc.mp hx
    exact done hRF hBF (by simp [mem_Icc]; omega)
      (mem_Icc.mpr ⟨by omega,hxb⟩) ⟨p,b,rfl⟩
      (by simp [mem_Icc]; omega) (by simp [mem_Icc]; omega)

theorem fringe_private_budget {n c a l r b : ℕ} {F : Finset (Finset ℕ)} {X : Finset ℕ}
    (hlr : l ≤ r) (hX : X ⊆ omittedPoints n F c)
    (howner : ∀ x ∈ X, ∃ A ∈ crookedAvoiders F c, x ∈ A ∧
      ∀ B ∈ F, c ∉ B → x ∈ B → B = A)
    (hfringe : ∀ x ∈ intervalFringe a l r b, x ∈ omittedPoints n F c ∧
      ∃ B ∈ F, c ∉ B ∧ IsIntervalMember B ∧ x ∈ B) :
    (l-a)+(b-r)+X.card ≤ (omittedPoints n F c).card := by
  classical
  have hd : Disjoint (intervalFringe a l r b) X := by
    rw [disjoint_left]
    intro x hx hxX
    obtain ⟨A,hA,_,ho⟩ := howner x hxX
    obtain ⟨_,B,hB,hcB,hI,hxB⟩ := hfringe x hx
    exact (mem_filter.mp hA).2 (ho B hB hcB hxB ▸ hI)
  have h := card_le_card (union_subset (fun _ hx => (hfringe _ hx).1) hX)
  rwa [card_union_of_disjoint hd,intervalFringe_card hlr] at h

#print axioms crooked_avoider_private_charges
#print axioms fringe_covered_and_omitted
#print axioms fringe_private_budget


def intervalAvoiderEndpoints (n : ℕ) (F : Finset (Finset ℕ)) (c : ℕ) :
    Finset (ℕ × ℕ) :=
  (Icc 1 n ×ˢ Icc 1 n).filter fun p => p.1 ≤ p.2 ∧ Icc p.1 p.2 ∈ F ∧ c ∉ Icc p.1 p.2

theorem interval_avoider_split {n c : ℕ} {F : Finset (Finset ℕ)} (hF : Admissible n F) :
    (F.filter fun B => c ∉ B).card ≤
      (intervalAvoiderEndpoints n F c).card+(crookedAvoiders F c).card := by
  classical
  let G := F.filter fun B => c ∉ B
  let I := intervalAvoiderEndpoints n F c
  let Z := crookedAvoiders F c
  let f : ℕ × ℕ → Finset ℕ := fun p => Icc p.1 p.2
  have hsub : G ⊆ I.image f ∪ Z := by
    intro B hBG
    by_cases h : IsIntervalMember B
    · obtain ⟨a,b,rfl⟩ := h
      have ⟨hBF,hBc⟩ := mem_filter.mp hBG
      obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr (hF.1.2 _ hBF)
      have hab := (mem_Icc.mp hx).1.trans (mem_Icc.mp hx).2
      have ha := hF.1.1.1 _ hBF a (mem_Icc.mpr ⟨le_rfl,hab⟩)
      have hb := hF.1.1.1 _ hBF b (mem_Icc.mpr ⟨hab,le_rfl⟩)
      exact mem_union_left _ (mem_image.mpr ⟨(a,b),mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_Icc.mpr ha,mem_Icc.mpr hb⟩,hab,hBF,hBc⟩,rfl⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hBG,h⟩)
  exact ((card_le_card hsub).trans (card_union_le _ _)).trans (Nat.add_le_add_right card_image_le _)

theorem actual_avoider_box {n c z : ℕ} {F : Finset (Finset ℕ)} (hF : Admissible n F)
    (hcz : c < z) (hcore : ∀ B ∈ F, c ∉ B → z ∈ B)
    (hne : (intervalAvoiderEndpoints n F c).Nonempty) :
    ∃ a l r b, c < a ∧ l ≤ r ∧ b ≤ n ∧
      intervalAvoiderEndpoints n F c ⊆ intervalBox a l r b ∧
      (∃ p, (l,p) ∈ intervalAvoiderEndpoints n F c) ∧
      ∀ x ∈ intervalFringe a l r b, x ∈ omittedPoints n F c ∧
        ∃ B ∈ F, c ∉ B ∧ IsIntervalMember B ∧ x ∈ B := by
  let I := intervalAvoiderEndpoints n F c
  obtain ⟨A,hA,ha⟩ := exists_min_image I Prod.fst hne
  obtain ⟨L,hL,hl⟩ := exists_max_image I Prod.fst hne
  obtain ⟨R,hR,hr⟩ := exists_min_image I Prod.snd hne
  obtain ⟨B,hB,hb⟩ := exists_max_image I Prod.snd hne
  have bounds (p : ℕ × ℕ) (hp : p ∈ I) :
      c < p.1 ∧ p.1 ≤ z ∧ z ≤ p.2 ∧ p.2 ≤ n ∧ Icc p.1 p.2 ∈ F := by
    obtain ⟨hbox,_,hF',hn⟩ := mem_filter.mp hp
    have hz := mem_Icc.mp (hcore _ hF' hn)
    have hn' := (mem_Icc.mp (mem_product.mp hbox).2).2
    have hcl : c < p.1 := by
      by_contra! h
      exact hn (mem_Icc.mpr ⟨h,hcz.le.trans hz.2⟩)
    exact ⟨hcl,hz.1,hz.2,hn',hF'⟩
  have hAl := bounds A hA
  have hLl := bounds L hL
  have hRl := bounds R hR
  have hBl := bounds B hB
  have hlr : L.1 ≤ R.2 := hLl.2.1.trans hRl.2.2.1
  refine ⟨A.1,L.1,R.2,B.2,hAl.1,hlr,hBl.2.2.2.1, ?_, ⟨L.2,hL⟩, ?_⟩
  · intro p hp
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨ha p hp,hl p hp⟩,mem_Icc.mpr ⟨hr p hp,hb p hp⟩⟩
  · exact fringe_covered_and_omitted hF hAl.1 hlr
      ⟨A.2,hr A hA,hAl.2.2.2.2⟩ ⟨B.1,hl B hB,ha B hB,hBl.2.2.2.2⟩
      ⟨L.2,hLl.2.2.2.2⟩ (ha L hL) ⟨R.1,ha R hR,hRl.2.2.2.2⟩

#print axioms actual_avoider_box
#print axioms interval_avoider_split

end Erdos272.Nonstarred
