import Nonstarred.Cutoff820.AllOrders.BlockCount

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

/-- Rows with a chosen longest progression of fixed pitch and at most u labels. -/
structure PitchPack (n h d u : ℕ) (F C : Finset (Finset ℕ))
    (P : Finset ℕ → Finset ℕ) (a : Finset ℕ → ℕ) : Prop where
  admiss : Admissible n F
  sub : C ⊆ crookedMembers F
  pos : 0 < d
  large : 2*u+2 ≤ h
  core : ∀ A ∈ C, CoreAt A (P A) d u
  long : ∀ A ∈ C, h+1 ≤ (P A).card
  rep : ∀ A ∈ C, ∀ x, x ∈ P A ↔ ∃ i < (P A).card, x = a A+i*d

namespace PitchPack
variable {n h d u x : ℕ} {F C G : Finset (Finset ℕ)}
    {P : Finset ℕ → Finset ℕ} {a : Finset ℕ → ℕ} {A B U : Finset ℕ}

def capacity (n d : ℕ) := (n-1)/d+1

theorem residue_bound (hb : U ⊆ Icc 1 n)
    (hm : ∀ x ∈ U, ∀ y ∈ U, x ≡ y [MOD d]) : U.card ≤ capacity n d := by
  rcases U.eq_empty_or_nonempty with he|hne
  · simp [he]
  let t := U.min' hne
  have ht : t ∈ U := min'_mem _ _
  have hlo (x) (hx : x ∈ U) : t ≤ x := min'_le _ _ hx
  have eq (x) (hx : x ∈ U) : (x-t)/d*d = x-t :=
    Nat.div_mul_cancel ((Nat.modEq_iff_dvd' (hlo x hx)).mp (hm t ht x hx))
  rw [← card_range (capacity n d)]
  apply card_le_card_of_injOn (fun x => (x-t)/d)
  · intro x hx
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (by have := (mem_Icc.mp (hb hx)).2; have := (mem_Icc.mp (hb ht)).1; omega)))
  · intro x hx y hy he
    have h₁ := eq x hx
    change (x-t)/d = (y-t)/d at he
    rw [he] at h₁
    have := eq y hy
    have := hlo x hx
    have := hlo y hy
    omega

variable (k : PitchPack n h d u F C P a)
include k

theorem member (ha : A ∈ C) : A ∈ F := (mem_filter.mp (k.sub ha)).1

theorem board (ha : A ∈ C) : A ⊆ Icc 1 n :=
  fun _ hx => mem_Icc.mpr (k.admiss.1.1.1 A (k.member ha) _ hx)

theorem size (ha : A ∈ C) : A.card ≤ capacity n d + u := by
  have c := k.core A ha
  have b := residue_bound (c.sub.trans (k.board ha))
    (fun x hx y hy => (c.line x hx y hy).residue)
  have := card_sdiff_add_card_eq_card c.sub
  have := c.loss
  omega

theorem first (ha : A ∈ C) : a A ∈ P A :=
  (k.rep A ha _).mpr ⟨0,by have := k.long A ha; omega,by simp⟩

theorem lower (ha : A ∈ C) (hx : x ∈ P A) : a A ≤ x := by
  obtain ⟨i,_,rfl⟩ := (k.rep A ha _).mp hx
  exact Nat.le_add_right _ _

theorem window (ha : A ∈ C) {i : ℕ} (hi : i+u+2 ≤ (P A).card) :
    block (a A+i*d) d (u+2) ⊆ P A := by
  intro y hy
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  have := mem_range.mp hj
  exact (k.rep A ha _).mpr ⟨i+j,by omega,by rw [Nat.add_mul,add_assoc]⟩

theorem sides (ha : A ∈ C) (hx : x ∈ P A) :
    block x d (u+2) ⊆ P A ∨ block (x-(u+1)*d) d (u+2) ⊆ P A := by
  obtain ⟨i,hi,rfl⟩ := (k.rep A ha _).mp hx
  have := k.large
  have := k.long A ha
  by_cases he : i < u+1
  · exact Or.inl (k.window ha (by omega))
  right
  have eq : a A+i*d-(u+1)*d = a A+(i-(u+1))*d := by
    rw [Nat.sub_mul,Nat.add_sub_assoc (Nat.mul_le_mul_right d (by omega : u+1 ≤ i))]
  rw [eq]
  exact k.window ha (by omega)

theorem clique (hg : G ⊆ C)
    (hs : ∀ A ∈ G, ∀ B ∈ G, A ≠ B → SharedBlock (P A) (P B) d u) :
    G.card ≤ n := by
  have hh := clique_labels k.admiss (hg.trans k.sub) P
    (fun A ha => k.core A (hg ha)) hs (Icc 1 n)
    (fun _ ha => sdiff_subset.trans (k.board (hg ha)))
  simpa [Nat.card_Icc] using hh.1.trans hh.2

theorem disjoint_labels (ha : A ∈ C) (hb : B ∈ C) (hne : A ≠ B)
    (h₁ : block x d (u+2) ⊆ P A) (h₂ : block x d (u+2) ⊆ P B) :
    Disjoint (A \ P A) B :=
  (k.core A ha).excludes (k.core B hb).sub
    (k.admiss.1.1.2 A (k.member ha) B (k.member hb) hne) (block_shared k.pos h₁ h₂)

theorem label_count (x : ℕ) :
    (C.filter fun A => x ∈ A \ P A).card ≤ n/(h-u) := by
  let S := C.filter fun A => x ∈ A \ P A
  have hh := k.large
  apply (Nat.le_div_iff_mul_le (by omega : 0 < h-u)).mpr
  have eq : (S.sigma fun _ => range (h-u)).card = S.card*(h-u) := by
    simp [card_sigma]
  change S.card*(h-u) ≤ n
  rw [← eq,← show (Icc 1 n).card = n by simp [Nat.card_Icc]]
  have win (A) (ha : A ∈ S) (i) (hi : i ∈ range (h-u)) :
      block (a A+i*d) d (u+2) ⊆ P A := by
    have hc := (mem_filter.mp ha).1
    have := k.long A hc
    have := mem_range.mp hi
    exact k.window hc (by omega)
  apply card_le_card_of_injOn (fun p : Σ _ : Finset ℕ, ℕ => a p.1+p.2*d)
  · rintro ⟨A,i⟩ hi
    obtain ⟨ha,hi⟩ := mem_sigma.mp hi
    have hc := (mem_filter.mp ha).1
    exact k.board hc ((k.core A hc).sub (win A ha i hi
      (mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩)))
  · rintro ⟨A,i⟩ hi ⟨B,j⟩ hj he
    change a A+i*d = a B+j*d at he
    obtain ⟨ha,hi⟩ := mem_sigma.mp hi
    obtain ⟨hb,hj⟩ := mem_sigma.mp hj
    by_cases e : A = B
    · subst B
      have eq := Nat.mul_right_cancel k.pos (Nat.add_left_cancel he)
      subst j
      rfl
    have w := win A ha i hi
    rw [he] at w
    obtain ⟨hc,hx⟩ := mem_filter.mp ha
    obtain ⟨hd,hy⟩ := mem_filter.mp hb
    exact (disjoint_left.mp (k.disjoint_labels hc hd e w (win B hb j hj)) hx
      (mem_sdiff.mp hy).1).elim

#print axioms label_count
end PitchPack
end Erdos272.Nonstarred.Cutoff820.AllOrders


namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical
namespace PitchPack
variable {n h d u x : ℕ} {F C G H : Finset (Finset ℕ)}
    {P : Finset ℕ → Finset ℕ} {a : Finset ℕ → ℕ} {A B U : Finset ℕ}

def Common (P : Finset ℕ → Finset ℕ) (d u : ℕ) (G : Finset (Finset ℕ)) :=
  ∃ t, ∀ A ∈ G, block t d (u+2) ⊆ P A

theorem common_root (hc : Common P d u G) : ∃ t, ∀ A ∈ G, t ∈ P A := by
  obtain ⟨t,ht⟩ := hc
  exact ⟨t,fun A ha => ht A ha (mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩)⟩

variable (k : PitchPack n h d u F C P a)
include k

theorem union_line (hg : G ⊆ C) (ht : ∃ t, ∀ A ∈ G, t ∈ P A) :
    Line (G.biUnion P) d := by
  obtain ⟨t,ht⟩ := ht
  intro x hx y hy
  obtain ⟨A,ha,hx⟩ := mem_biUnion.mp hx
  obtain ⟨B,hb,hy⟩ := mem_biUnion.mp hy
  have p := (k.core A (hg ha)).line t (ht A ha) x hx
  have q := (k.core B (hg hb)).line t (ht B hb) y hy
  refine ⟨dvd_refl _,p.residue.symm.trans q.residue,?_⟩
  intro z hl hr hm
  by_cases e : min t x ≤ z ∧ z ≤ max t x
  · exact mem_biUnion.mpr ⟨A,ha,p.fill z e.1 e.2 (p.residue.trans hm)⟩
  exact mem_biUnion.mpr ⟨B,hb,q.fill z (by omega) (by omega) (p.residue.trans hm)⟩

theorem union_cap (hg : G ⊆ C) (ht : ∃ t, ∀ A ∈ G, t ∈ P A) :
    (G.biUnion P).card ≤ capacity n d := by
  refine residue_bound ?_ (fun x hx y hy => (k.union_line hg ht x hx y hy).residue)
  intro x hx
  obtain ⟨A,ha,hx⟩ := mem_biUnion.mp hx
  exact k.board (hg ha) ((k.core A (hg ha)).sub hx)

/-- A set meeting every row but too small for distinct labels must meet a core. -/
theorem hit (hg : G ⊆ C) (hc : Common P d u G) (hs : U.card < G.card)
    (hm : ∀ A ∈ G, (A ∩ U).Nonempty) : (G.biUnion P ∩ U).Nonempty := by
  obtain ⟨t,ht⟩ := hc
  by_contra he
  apply not_le_of_gt hs
  have em (A) (ha : A ∈ G) : ∃ x, x ∈ A ∩ U := hm A ha
  choose! f hf using em
  apply card_le_card_of_injOn f
  · exact fun A ha => (mem_inter.mp (hf A ha)).2
  intro A ha B hb eq
  by_contra ne
  obtain ⟨ha',hu⟩ := mem_inter.mp (hf A ha)
  have hl : f A ∈ A \ P A := mem_sdiff.mpr ⟨ha',fun h =>
    he ⟨_,mem_inter.mpr ⟨mem_biUnion.mpr ⟨A,ha,h⟩,hu⟩⟩⟩
  apply disjoint_left.mp (k.disjoint_labels (hg ha) (hg hb) ne (ht A ha) (ht B hb)) hl
  rw [eq]
  exact (mem_inter.mp (hf B hb)).1

theorem heavy_meet (hg : G ⊆ C) (hh : H ⊆ C) (gc : Common P d u G) (hc : Common P d u H)
    (gs : capacity n d + u < G.card) (hs : capacity n d + u < H.card) :
    (G.biUnion P ∩ H.biUnion P).Nonempty := by
  apply k.hit hg gc (lt_of_le_of_lt (k.union_cap hh (common_root hc)) (by omega))
  intro A ha
  rw [inter_comm]
  exact k.hit hh hc ((k.size (hg ha)).trans_lt hs) fun B hb =>
    admissible_members_meet k.admiss (k.member (hh hb)) (k.member (hg ha))

/-- Take every heavy subfamily into account, including ones that might survive deletion. -/
theorem pivot : ∃ x : ℕ, ∀ G ⊆ C, Common P d u G → capacity n d + u < G.card →
    x ∈ G.biUnion P := by
  let D := C.powerset.filter fun G => Common P d u G ∧ capacity n d + u < G.card
  have info (G) : G ∈ D ↔ G ⊆ C ∧ Common P d u G ∧ capacity n d + u < G.card := by
    simp only [D,mem_filter,mem_powerset]
  have pair (G) (hg : G ∈ D) (H) (hh : H ∈ D) :
      (G.biUnion P ∩ H.biUnion P).Nonempty := by
    obtain ⟨g,c,s⟩ := (info G).mp hg
    obtain ⟨i,j,l⟩ := (info H).mp hh
    exact k.heavy_meet g i c j s l
  have lo (G) (hg : G ∈ D) : ∃ z ∈ G.biUnion P, ∀ y ∈ G.biUnion P, z ≤ y := by
    have ne := pair G hg G hg
    rw [inter_self] at ne
    exact ⟨_,min'_mem _ ne,fun y hy => min'_le _ y hy⟩
  choose! z hz le using lo
  rcases D.eq_empty_or_nonempty with e|ne
  · refine ⟨0,fun G hg hc hs => ?_⟩
    have := (info G).mpr ⟨hg,hc,hs⟩
    simp [e] at this
  obtain ⟨H,hh,hm⟩ := exists_max_image D z ne
  refine ⟨z H,fun G hg hc hs => ?_⟩
  have g := (info G).mpr ⟨hg,hc,hs⟩
  obtain ⟨y,hy⟩ := pair G g H hh
  obtain ⟨gy,hy⟩ := mem_inter.mp hy
  have hl := k.union_line hg (common_root hc) _ (hz G g) _ gy
  have hr := k.union_line ((info H).mp hh).1 (common_root ((info H).mp hh).2.1) _ (hz H hh) _ hy
  have := hm G g
  have := le H hh y hy
  exact hl.fill _ (by omega) (by omega) (hl.residue.trans hr.residue.symm)

#print axioms pivot
end PitchPack
end Erdos272.Nonstarred.Cutoff820.AllOrders


namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical
namespace PitchPack
variable {n h d u x : ℕ} {F C G H : Finset (Finset ℕ)}
    {P : Finset ℕ → Finset ℕ} {a : Finset ℕ → ℕ} {A B U : Finset ℕ}

theorem shared_of_card (hp : Line A d) (hq : Line B d)
    (hs : u+1 < (A ∩ B).card) : SharedBlock A B d u := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < (A ∩ B).card by omega)
  have aux (i j : ℕ) (hi : i ∈ A ∩ B) (hj : j ∈ A ∩ B) (hlt : i < j) :
      SharedBlock A B d u := by
    have p := hp i (mem_inter.mp hi).1 j (mem_inter.mp hj).1
    have q := hq i (mem_inter.mp hi).2 j (mem_inter.mp hj).2
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) ((Nat.modEq_iff_dvd' hlt.le).mp p.residue)
    exact ⟨hs,i,hi,mem_inter.mpr ⟨p.fill _ (by omega) (by omega) (by simp [Nat.ModEq]),
      q.fill _ (by omega) (by omega) (by simp [Nat.ModEq])⟩⟩
  rcases lt_or_gt_of_ne ne with h|h
  · exact aux x y hx hy h
  · exact aux y x hy hx h

variable (k : PitchPack n h d u F C P a)
include k

theorem site_bound {z : ℕ} (small : ∀ G ⊆ C, Common P d u G → G.card ≤ z) (x : ℕ) :
    (C.filter fun A => x ∈ P A).card ≤ 2*z := by
  let W := fun t => C.filter fun A => block t d (u+2) ⊆ P A
  have hw (t) : (W t).card ≤ z := small _ (filter_subset _ _)
    ⟨t,fun _ ha => (mem_filter.mp ha).2⟩
  have sub : (C.filter fun A => x ∈ P A) ⊆ W x ∪ W (x-(u+1)*d) := by
    intro A ha
    obtain ⟨ha,hx⟩ := mem_filter.mp ha
    rcases k.sides ha hx with l|r
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,l⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨ha,r⟩)
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (hw _) (hw _)))

theorem removed (x : ℕ) : (C.filter fun A => x ∈ P A).card ≤
    n + if d ≤ n/(2*h-u) then n else 0 := by
  split
  · rw [← two_mul]
    apply k.site_bound
    rintro G hg ⟨t,ht⟩
    exact k.clique hg (fun A ha B hb _ => block_shared k.pos (ht A ha) (ht B hb))
  rename_i hd
  rw [add_zero]
  have hc : capacity n d ≤ 2*h-u := by
    have := k.large
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 2*h-u),mul_comm] at hd
    have he : (n-1)/d < 2*h-u := (Nat.div_lt_iff_lt_mul k.pos).mpr (by omega)
    exact he
  let D := C.filter fun A => x ∈ P A
  have sub : D ⊆ C := filter_subset _ _
  have cap := (k.union_cap sub ⟨x,fun _ ha => (mem_filter.mp ha).2⟩).trans hc
  apply k.clique sub
  intro A ha B hb _
  have hu : P A ∪ P B ⊆ D.biUnion P := union_subset
    (subset_biUnion_of_mem P ha) (subset_biUnion_of_mem P hb)
  have := (card_le_card hu).trans cap
  have := card_union_add_card_inter (P A) (P B)
  have := k.long A (sub ha)
  have := k.long B (sub hb)
  have := k.large
  exact shared_of_card (k.core A (sub ha)).line (k.core B (sub hb)).line (by omega)

omit k in
theorem union_budget {α β : Type} [DecidableEq β] {S : Finset α} {f : α → Finset β}
    {v : ℕ} (hf : ∀ x ∈ S, (f x).card ≤ v) : (S.biUnion f).card ≤ S.card*v := by
  apply card_biUnion_le.trans
  simpa using (sum_le_sum hf)

theorem residual_count {z : ℕ} (small : ∀ G ⊆ C, Common P d u G → G.card ≤ z) :
    C.card ≤ 4*(u+1)*z + u*(n/(h-u)) := by
  let L := fun A => A \ P A
  let D := fun A => insert (a A) (L A)
  let T := fun A => (D A).biUnion fun x => C.filter fun B => x ∈ P B
  let S := fun A => (L A).biUnion fun x => C.filter fun B => x ∈ L B
  have touch (A B) (ha : A ∈ C) (hb : B ∈ C) (x) (hx : x ∈ A) (hy : x ∈ P B)
      (ho : x ∈ P A → a B ≤ a A) : B ∈ T A := by
    by_cases hp : x ∈ P A
    · have hm := (k.core A ha).line x hp _ (k.first ha)
      have := k.lower ha hp
      have := ho hp
      exact mem_biUnion.mpr ⟨a A,mem_insert_self _ _,mem_filter.mpr ⟨hb,
        ((k.core B hb).line x hy _ (k.first hb)).fill _ (by omega) (by omega) hm.residue⟩⟩
    exact mem_biUnion.mpr ⟨x,mem_insert_of_mem (mem_sdiff.mpr ⟨hx,hp⟩),
      mem_filter.mpr ⟨hb,hy⟩⟩
  let W := fun A => (({A} : Finset _) ×ˢ T A) ∪ (T A ×ˢ {A}) ∪ ({A} ×ˢ S A)
  have cover : C ×ˢ C ⊆ C.biUnion W := by
    rintro ⟨A,B⟩ hab
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨x,hx⟩ := admissible_members_meet k.admiss (k.member ha) (k.member hb)
    obtain ⟨hx,hy⟩ := mem_inter.mp hx
    have l (h : B ∈ T A) : (A,B) ∈ C.biUnion W :=
      mem_biUnion.mpr ⟨A,ha,mem_union_left _ (mem_union_left _
        (mem_product.mpr ⟨mem_singleton_self _,h⟩))⟩
    have r (h : A ∈ T B) : (A,B) ∈ C.biUnion W :=
      mem_biUnion.mpr ⟨B,hb,mem_union_left _ (mem_union_right _
        (mem_product.mpr ⟨h,mem_singleton_self _⟩))⟩
    by_cases p : x ∈ P A
    · by_cases q : x ∈ P B
      · rcases le_total (a B) (a A) with e|e
        · exact l (touch A B ha hb x hx q (fun _ => e))
        · exact r (touch B A hb ha x hy p (fun _ => e))
      exact r (touch B A hb ha x hy p (fun h => (q h).elim))
    by_cases q : x ∈ P B
    · exact l (touch A B ha hb x hx q (fun h => (p h).elim))
    have hs : B ∈ S A := mem_biUnion.mpr ⟨x,mem_sdiff.mpr ⟨hx,p⟩,
      mem_filter.mpr ⟨hb,mem_sdiff.mpr ⟨hy,q⟩⟩⟩
    exact mem_biUnion.mpr ⟨A,ha,mem_union_right _
      (mem_product.mpr ⟨mem_singleton_self _,hs⟩)⟩
  have cost (A) (ha : A ∈ C) : (W A).card ≤ 4*(u+1)*z + u*(n/(h-u)) := by
    have hl : (L A).card ≤ u := (k.core A ha).loss
    have hd : (D A).card ≤ u+1 := (card_insert_le _ _).trans (Nat.add_le_add_right hl 1)
    have ht : (T A).card ≤ (u+1)*(2*z) :=
      (union_budget (S := D A) (f := fun x => C.filter fun B => x ∈ P B)
        (fun x _ => k.site_bound small x)).trans (Nat.mul_le_mul_right _ hd)
    have hs : (S A).card ≤ u*(n/(h-u)) :=
      (union_budget (S := L A) (f := fun x => C.filter fun B => x ∈ L B)
        (fun x _ => k.label_count x)).trans (Nat.mul_le_mul_right _ hl)
    unfold W
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add (card_union_le _ _) le_rfl).trans
    simp only [card_product,card_singleton,one_mul,mul_one]
    nlinarith only [ht,hs]
  have hh := (card_le_card cover).trans (union_budget cost)
  rw [card_product] at hh
  by_cases hc : C.card = 0
  · simp [hc]
  exact Nat.le_of_mul_le_mul_left hh (Nat.pos_of_ne_zero hc)

theorem pitch_count : C.card ≤ n + (if d ≤ n/(2*h-u) then n else 0) +
    4*(u+1)*(capacity n d+u) + u*(n/(h-u)) := by
  obtain ⟨t,ht⟩ := k.pivot
  let R := C.filter fun A => t ∉ P A
  have sub : R ⊆ C := filter_subset _ _
  have kr : PitchPack n h d u F R P a := ⟨k.admiss,sub.trans k.sub,k.pos,k.large,
    fun A ha => k.core A (sub ha),fun A ha => k.long A (sub ha),fun A ha => k.rep A (sub ha)⟩
  have small (G) (hg : G ⊆ R) (hc : Common P d u G) : G.card ≤ capacity n d+u := by
    by_contra! he
    obtain ⟨A,ha,hp⟩ := mem_biUnion.mp (ht G (hg.trans sub) hc he)
    exact (mem_filter.mp (hg ha)).2 hp
  have hh := Nat.add_le_add (k.removed t) (kr.residual_count small)
  unfold R at hh
  rw [filter_card_add_filter_neg_card_eq_card (fun A => t ∈ P A)] at hh
  simpa only [add_assoc] using hh

#print axioms removed
#print axioms residual_count
#print axioms pitch_count
end PitchPack
end Erdos272.Nonstarred.Cutoff820.AllOrders

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset PitchPack
open scoped Classical

def pitchBudget (n h u : ℕ) :=
  n/h*n + n/(2*h-u)*n +
    4*(u+1)*(∑ d ∈ Icc 1 (n/h), (capacity n d+u)) + n/h*(u*(n/(h-u)))

theorem scaled_pitch_sum {F E : Finset (Finset ℕ)} {n h u : ℕ} (hF : Admissible n F)
    (hh : 2*u+2 ≤ h) (hs : ∀ A ∈ crookedMembers F, A ∉ E → h+1+u ≤ A.card) :
    lowCount F E u ≤ pitchBudget n h u := by
  let C := (crookedMembers F \ E).filter fun A => deficit A ≤ u
  have hc : C ⊆ crookedMembers F := (filter_subset _ _).trans sdiff_subset
  have hf : C ⊆ F := hc.trans (filter_subset _ _)
  let D := Icc 1 (n/h)
  have info (A) : ∃ P d a, A ∈ C → CoreAt A P d u ∧ h+1 ≤ P.card ∧ d ∈ D ∧
      ∀ x, x ∈ P ↔ ∃ i < P.card, x = a+i*d := by
    by_cases ha : A ∈ C
    · obtain ⟨L⟩ := layout_of_deficit (nonempty_iff_ne_empty.mpr (hF.1.2 A (hf ha)))
        (mem_filter.mp ha).2
      have hl := L.isCore.loss
      rw [card_sdiff L.isCore.sub] at hl
      have := hs A (hc ha) (mem_sdiff.mp (mem_filter.mp ha).1).2
      have hlen : h+1 ≤ L.core.card := by omega
      have hu := (hF.1.1.1 A (hf ha) _ (L.isCore.sub ((L.rep _).mpr ⟨h,hlen,rfl⟩))).2
      exact ⟨L.core,L.pitch,L.start,fun _ => ⟨L.isCore,hlen,mem_Icc.mpr ⟨L.isCore.pos,
        (Nat.le_div_iff_mul_le (by omega : 0 < h)).mpr (by rw [mul_comm]; omega)⟩,L.rep⟩⟩
    exact ⟨∅,0,0,fun e => (ha e).elim⟩
  choose P d a g using info
  let S := fun t => C.filter fun A => d A = t
  have sub : C ⊆ D.biUnion S := fun A ha =>
    mem_biUnion.mpr ⟨_,(g A ha).2.2.1,mem_filter.mpr ⟨ha,rfl⟩⟩
  have pack (t) (ht : t ∈ D) : PitchPack n h t u F (S t) P a := by
    have inc : S t ⊆ C := filter_subset _ _
    refine ⟨hF,inc.trans hc,(mem_Icc.mp ht).1,hh,?_,fun A ha => (g A (inc ha)).2.1,?_⟩
    · intro A ha
      rw [← (mem_filter.mp ha).2]
      exact (g A (inc ha)).1
    · intro A ha
      rw [← (mem_filter.mp ha).2]
      exact (g A (inc ha)).2.2.2
  have bound := ((card_le_card sub).trans card_biUnion_le).trans
    (sum_le_sum (fun t ht => (pack t ht).pitch_count))
  have he : (∑ d ∈ D, if d ≤ n/(2*h-u) then n else 0) ≤ n/(2*h-u)*n := by
    rw [← sum_filter,sum_const,smul_eq_mul]
    apply Nat.mul_le_mul_right
    have sub' : (D.filter fun d => d ≤ n/(2*h-u)) ⊆ Icc 1 (n/(2*h-u)) := by
      intro t ht
      exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp ht).1).1,(mem_filter.mp ht).2⟩
    simpa [Nat.card_Icc] using card_le_card sub'
  have hD : D.card = n/h := by simp [D,Nat.card_Icc]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul,hD] at bound
  exact bound.trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl he) le_rfl) le_rfl)

#print axioms scaled_pitch_sum
end Erdos272.Nonstarred.Cutoff820.AllOrders
