import Nonstarred.Cutoff820.AllOrders.Tracks

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

/-- A triple is intrinsic if it cannot be covered by an AP inside its row. -/
noncomputable def intrinsic (A : Finset ℕ) :=
  (A.powersetCard 3).filter (fun t => ∀ P ⊆ A, NonemptyAP P → ¬t ⊆ P)

noncomputable def longest (A : Finset ℕ) :=
  (A.powerset.filter NonemptyAP).sup Finset.card

structure NextSite (A : Finset ℕ) (x y : ℕ) : Prop where
  left : x ∈ A
  right : y ∈ A
  lt : x < y
  gap : ∀ z ∈ A, x < z → y ≤ z

variable {A : Finset ℕ} {x y z : ℕ}

theorem NextSite.base (h : NextSite A x y) : Base {x,y} x y (y-x) := by
  have := h.lt
  refine ⟨by omega,dvd_refl _,by omega,?_⟩
  intro t
  simp only [mem_insert,mem_singleton]
  constructor
  · rintro (rfl|rfl)
    · exact ⟨le_rfl,by omega,Nat.ModEq.refl _⟩
    · exact ⟨by omega,le_rfl,(Nat.modEq_iff_dvd' h.lt.le).mpr (dvd_refl _)⟩
  · rintro ⟨hl,hr,hm⟩
    by_cases e : t = x
    · exact Or.inl e
    have := Nat.le_of_dvd (show 0 < t-x by omega) ((Nat.modEq_iff_dvd' hl).mp hm)
    omega

noncomputable def chainAt (A : Finset ℕ) (x y : ℕ) :=
  A.filter (fun t => Track A x y (y-x) (y-x) t)

theorem NextSite.ends (h : NextSite A x y) : ({x,y} : Finset ℕ) ⊆ chainAt A x y := by
  have sub : ({x,y} : Finset ℕ) ⊆ A := insert_subset h.left (singleton_subset_iff.mpr h.right)
  intro t ht
  obtain ⟨hl,hr,hm⟩ := (h.base.mem t).mp ht
  exact mem_filter.mpr ⟨sub ht,dvd_refl _,hm,fun s hs hu hd =>
    sub ((h.base.mem s).mpr ⟨by omega,by omega,hd⟩)⟩

theorem NextSite.chain_ap (h : NextSite A x y) : NonemptyAP (chainAt A x y) := by
  have hxy := h.lt
  apply full_track_ap (m := y-x) (d := y-x) (by omega) hxy.le
    (h.ends (by simp : x ∈ ({x,y} : Finset ℕ)))
  intro t ht
  obtain ⟨_,ht'⟩ := mem_filter.mp ht
  refine ⟨dvd_refl _,ht'.residue,?_⟩
  intro s hs hu hd
  exact mem_filter.mpr ⟨ht'.fill s hs hu hd,dvd_refl _,hd,fun i hi hj hr =>
    ht'.fill i (by omega) (by omega) hr⟩

theorem NextSite.cover {P : Finset ℕ} (h : NextSite A x y) (hp : P ⊆ A)
    (hap : NonemptyAP P) (hs : ({x,y,z} : Finset ℕ) ⊆ P) : z ∈ chainAt A x y := by
  have sub : ({x,y} : Finset ℕ) ⊆ P := by
    intro t ht
    apply hs
    simp only [mem_insert,mem_singleton] at *
    tauto
  have hz : z ∈ P := hs (by simp)
  have hi : NonemptyAP (A ∩ P) := by rwa [inter_eq_right.mpr hp]
  obtain ⟨d,hd,_⟩ := common_track h.base (sub.trans hp) sub hi (hp hz) hz
  have hxy := h.lt
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd.dvd (by omega)
  have hl := Nat.le_of_dvd (show 0 < y-x by omega) hd.dvd
  have ht := hd.fill (x+d) (by omega) (by omega) (by simp [Nat.ModEq])
  have := h.gap _ ht (by omega)
  have he : d = y-x := by omega
  subst d
  exact mem_filter.mpr ⟨hp hz,hd⟩

theorem NextSite.intrinsic (h : NextSite A x y) (hz : z ∈ A \ chainAt A x y) :
    ({x,y,z} : Finset ℕ) ∈ AllOrders.intrinsic A := by
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hz
  have hn : z ∉ ({x,y} : Finset ℕ) := fun ht => hb (h.ends ht)
  simp only [mem_insert,mem_singleton,not_or] at hn
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,fun P hp hap hs =>
    hb (h.cover hp hap hs)⟩
  · exact insert_subset h.left (insert_subset h.right (singleton_subset_iff.mpr ha))
  · rw [card_insert_of_not_mem (by simp [h.lt.ne,Ne.symm hn.1]),card_pair (Ne.symm hn.2)]

#print axioms NextSite.intrinsic
end Erdos272.Nonstarred.Cutoff820.AllOrders

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

variable {A : Finset ℕ} {x y z u v w : ℕ}

theorem next_unique (h : NextSite A x y) (g : NextSite A x z) : y = z :=
  le_antisymm (h.gap z g.right g.lt) (g.gap y h.right h.lt)

theorem next_exists (hx : x ∈ A) (hy : y ∈ A) (hxy : x < y) :
    ∃ z, NextSite A x z := by
  let T := A.filter (fun t => x < t)
  have ht : T.Nonempty := ⟨y,mem_filter.mpr ⟨hy,hxy⟩⟩
  obtain ⟨ha,hb⟩ := mem_filter.mp (min'_mem T ht)
  exact ⟨_,hx,ha,hb,fun z hz hl => min'_le T z (mem_filter.mpr ⟨hz,hl⟩)⟩

private theorem ordered_overlap (h : NextSite A x y) (g : NextSite A u v)
    (he : ({x,y,z} : Finset ℕ) = {u,v,w}) (hlt : x < u) : NextSite A w u := by
  have hx : x ∈ ({u,v,w} : Finset ℕ) := he ▸ (by simp : x ∈ ({x,y,z} : Finset ℕ))
  have hu : u ∈ ({x,y,z} : Finset ℕ) := by rw [he]; simp
  have hv : v ∈ ({x,y,z} : Finset ℕ) := by rw [he]; simp
  simp only [mem_insert,mem_singleton] at hx hu hv
  have := h.gap u g.left hlt
  have := g.lt
  have e : x = w := by omega
  have e' : y = u := by omega
  rwa [← e,← e']

private noncomputable def code (A : Finset ℕ) (f : ℕ → ℕ) (p : Σ _ : ℕ, ℕ) :
    ℕ ⊕ Finset ℕ :=
  if NextSite A p.2 p.1 then .inl p.1 else .inr {p.1,f p.1,p.2}

private theorem code_inj {f : ℕ → ℕ} (h : NextSite A x (f x)) (g : NextSite A u (f u))
    (hz : z ∈ A \ chainAt A x (f x)) (_hw : w ∈ A \ chainAt A u (f u))
    (he : code A f ⟨x,z⟩ = code A f ⟨u,w⟩) : x = u ∧ z = w := by
  simp only [code] at he
  split_ifs at he with a b b
  · have e := Sum.inl.inj he
    subst u
    refine ⟨rfl,?_⟩
    rcases lt_trichotomy z w with l|l|l
    · exact (not_lt_of_ge (a.gap w b.left l) b.lt).elim
    · exact l
    · exact (not_lt_of_ge (b.gap z a.left l) a.lt).elim
  · have e := Sum.inr.inj he
    rcases lt_trichotomy x u with l|l|l
    · exact (b (ordered_overlap h g e l)).elim
    · subst u
      have ht : z ∈ ({x,f x,w} : Finset ℕ) := by rw [← e]; simp
      have hn : z ∉ ({x,f x} : Finset ℕ) := fun h' => (mem_sdiff.mp hz).2 (h.ends h')
      simp only [mem_insert,mem_singleton] at ht hn
      exact ⟨rfl,by tauto⟩
    · exact (a (ordered_overlap g h e.symm l)).elim

theorem consecutive_price (A : Finset ℕ) :
    (A.card-1)*(A.card-longest A) ≤ (intrinsic A).card + (A.card-2) := by
  by_cases hl : A.card < 2
  · rw [show A.card-1 = 0 by omega,zero_mul]
    exact Nat.zero_le _
  have hn := card_pos.mp (show 0 < A.card by omega)
  let X := A.erase (A.max' hn)
  let Y := X.erase (A.min' hn)
  have hx : X.card = A.card-1 := card_erase_of_mem (max'_mem _ _)
  have hy : Y.card = A.card-2 := by
    have hne : A.min' hn ≠ A.max' hn := by
      intro e
      have hs : A ⊆ {A.min' hn} := by
        intro t ht
        have := min'_le A t ht
        have := le_max' A t ht
        exact mem_singleton.mpr (by omega)
      have := card_le_card hs
      rw [card_singleton] at this
      omega
    unfold Y
    rw [card_erase_of_mem (mem_erase.mpr ⟨hne,min'_mem _ _⟩),hx]
    omega
  have data (t) : ∃ u, t ∈ X → NextSite A t u := by
    by_cases ht : t ∈ X
    · obtain ⟨he,ha⟩ := mem_erase.mp ht
      obtain ⟨u,hu⟩ := next_exists ha (max'_mem A hn) ((le_max' A t ha).lt_of_ne he)
      exact ⟨u,fun _ => hu⟩
    · exact ⟨0,fun h => (ht h).elim⟩
  choose f hf using data
  let D := fun t => A \ chainAt A t (f t)
  have low (t) (ht : t ∈ X) : A.card-longest A ≤ (D t).card := by
    have sub : chainAt A t (f t) ⊆ A := filter_subset _ _
    have hle : (chainAt A t (f t)).card ≤ longest A :=
      le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr sub,(hf t ht).chain_ap⟩)
    exact (Nat.sub_le_sub_left hle _).trans (le_card_sdiff _ _)
  have bound : (X.sigma D).card ≤ (Y.disjSum (intrinsic A)).card := by
    apply card_le_card_of_injOn (code A f)
    · rintro ⟨t,r⟩ hp
      obtain ⟨ht,hr⟩ := mem_sigma.mp hp
      simp only [code]
      split
      · next h =>
          exact inl_mem_disjSum.mpr (mem_erase.mpr
            ⟨(lt_of_le_of_lt (min'_le A r h.left) h.lt).ne',ht⟩)
      · exact inr_mem_disjSum.mpr ((hf t ht).intrinsic hr)
    · rintro ⟨t,r⟩ ht ⟨s,l⟩ hs he
      obtain ⟨ht,hr⟩ := mem_sigma.mp ht
      obtain ⟨hs,hl'⟩ := mem_sigma.mp hs
      obtain ⟨rfl,rfl⟩ := code_inj (hf t ht) (hf s hs) hr hl' he
      rfl
  rw [card_sigma,card_disjSum,hy] at bound
  have hsum := sum_le_sum low
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,hx] at hsum
  exact (hsum.trans bound).trans (Nat.add_comm _ _).le

#print axioms consecutive_price
end Erdos272.Nonstarred.Cutoff820.AllOrders
