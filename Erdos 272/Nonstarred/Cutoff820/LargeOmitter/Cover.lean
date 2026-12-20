import Nonstarred.Cutoff820.DivisorBudget.Singleton
import Nonstarred.Cutoff820.LargeExclusiveSplit
import Nonstarred.Cutoff820.CoreThreshold.StrictPair

namespace Erdos272.Nonstarred.Cutoff820
open Finset

/-- Every triple needs a private leaf if no edge has two non-leaf ends.
Such private leaves cannot exhaust the exterior board. -/
theorem shared_edge {c : ℕ} {U : Finset ℕ} {T : Finset (Finset ℕ)}
    (hu : 0 < U.card) (ht : U.card ≤ T.card)
    (hT : ∀ A ∈ T, c ∈ A ∧ A.card = 3 ∧ A.erase c ⊆ U) :
    ∃ A ∈ T, ∀ x ∈ A.erase c, ∃ B ∈ T, B ≠ A ∧ x ∈ B := by
  classical
  by_contra! h
  have aux (A : Finset ℕ) : ∃ x, A ∈ T →
      x ∈ A.erase c ∧ ∀ B ∈ T, B ≠ A → x ∉ B := by
    by_cases ha : A ∈ T
    · obtain ⟨x,hx,hp⟩ := h A ha
      exact ⟨x,fun _ => ⟨hx,hp⟩⟩
    · exact ⟨0,fun h => (ha h).elim⟩
  choose f hf using aux
  have hi : Set.InjOn f T := by
    intro A ha B hb he
    by_contra hne
    exact (hf B hb).2 A ha hne (he ▸ (mem_erase.mp (hf A ha).1).2)
  have hsub : T.image f ⊆ U := by
    intro x hx
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
    exact (hT A ha).2.2 (hf A ha).1
  have heq := eq_of_subset_of_card_le hsub (by rw [card_image_of_injOn hi]; exact ht)
  obtain ⟨A,ha⟩ := card_pos.mp (hu.trans_le ht)
  have hs : A.erase c ⊆ {f A} := by
    intro x hx
    have hu' := (hT A ha).2.2 hx
    rw [← heq] at hu'
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hu'
    have he : A = B := by
      by_contra hne
      exact (hf B hb).2 A ha hne (mem_erase.mp hx).2
    simp [he]
  have := card_le_card hs
  rw [card_erase_of_mem (hT A ha).1,(hT A ha).2.1,card_singleton] at this
  omega

private theorem second_leaf {A B : Finset ℕ} {c x z : ℕ}
    (ha : A = insert c {x,z}) (hb : B.card = 3)
    (hc : c ∈ B) (hx : x ∈ B) (hne : B ≠ A) (hcx : c ≠ x) :
    ∃ y ∈ B, y ≠ z ∧ ∀ D : Finset ℕ, (D ∩ B).Nonempty → c ∉ D → x ∉ D → y ∈ D := by
  have hn : ¬ B ⊆ A := by
    intro h
    have hle : A.card ≤ 3 := by
      rw [ha]
      exact (card_insert_le _ _).trans (Nat.add_le_add_right (card_le_two) _)
    exact hne (eq_of_subset_of_card_le h (by omega))
  obtain ⟨y,hy,hya⟩ := not_subset.mp hn
  rw [ha] at hya
  simp only [mem_insert,mem_singleton,not_or] at hya
  have he : insert c ({x,y} : Finset ℕ) = B := by
    apply eq_of_subset_of_card_le
    · exact insert_subset_iff.mpr ⟨hc,insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩⟩
    · rw [hb]
      rw [card_insert_of_not_mem (by simp [hcx,Ne.symm hya.1]),
        card_insert_of_not_mem (by simp [Ne.symm hya.2.1]),card_singleton]
  refine ⟨y,hy,hya.2.2,?_⟩
  rintro D ⟨u,hu⟩ hdc hdx
  rw [← he] at hu
  simp only [mem_inter,mem_insert,mem_singleton] at hu
  rcases hu.2 with rfl | rfl | rfl
  · exact (hdc hu.1).elim
  · exact (hdx hu.1).elim
  · exact hu.1

theorem triple_pair_cover {n c : ℕ} {F T : Finset (Finset ℕ)}
    (hn : 2 ≤ n) (hc : c ∈ Icc 1 n) (hF : Admissible n F)
    (ht : n-1 ≤ T.card) (hT : ∀ A ∈ T, A ∈ F ∧ c ∈ A ∧ A.card = 3) :
    ∃ x z y w : ℕ, x ≠ z ∧ z ≠ y ∧ x ≠ w ∧
      ∀ D ∈ F, c ∉ D → (x ∈ D ∧ z ∈ D) ∨ (z ∈ D ∧ y ∈ D) ∨ (x ∈ D ∧ w ∈ D) := by
  have hu : ((Icc 1 n).erase c).card = n-1 := by
    rw [card_erase_of_mem hc,Nat.card_Icc,Nat.add_sub_cancel]
  obtain ⟨A,ha,hx⟩ := shared_edge (c := c) (U := (Icc 1 n).erase c)
    (by omega) (hu.le.trans ht) (by
      intro A ha
      obtain ⟨hf,hc',hs⟩ := hT A ha
      exact ⟨hc',hs,fun u h => mem_erase.mpr ⟨(mem_erase.mp h).1,
        mem_Icc.mpr (hF.1.1.1 A hf u (mem_erase.mp h).2)⟩⟩)
  obtain ⟨haf,hca,hsa⟩ := hT A ha
  have h2 : (A.erase c).card = 2 := by rw [card_erase_of_mem hca,hsa]
  obtain ⟨x,z,hxz,he⟩ := card_eq_two.mp h2
  have hx' : x ∈ A.erase c := by simp [he]
  have hz' : z ∈ A.erase c := by simp [he]
  have ht' : A = insert c {x,z} := by rw [← he,insert_erase hca]
  obtain ⟨B,hb,hba,hxb⟩ := hx x hx'
  obtain ⟨C,hc',hca',hzc⟩ := hx z hz'
  obtain ⟨hbf,hcb,hsb⟩ := hT B hb
  obtain ⟨hcf,hcc,hsc⟩ := hT C hc'
  obtain ⟨y,_,hy,hdy⟩ := second_leaf ht' hsb hcb hxb hba (mem_erase.mp hx').1.symm
  obtain ⟨w,_,hw,hdw⟩ := second_leaf (ht'.trans (by rw [pair_comm x z]))
    hsc hcc hzc hca' (mem_erase.mp hz').1.symm
  refine ⟨x,z,y,w,hxz,hy.symm,hw.symm,?_⟩
  intro D hd hdc
  obtain ⟨u,hu'⟩ := admissible_members_meet hF hd haf
  rw [ht'] at hu'
  simp only [mem_inter,mem_insert,mem_singleton] at hu'
  have hor : x ∈ D ∨ z ∈ D := by
    rcases hu'.2 with rfl | rfl | rfl
    · exact (hdc hu'.1).elim
    · exact Or.inl hu'.1
    · exact Or.inr hu'.1
  by_cases hxD : x ∈ D
  · by_cases hzD : z ∈ D
    · exact Or.inl ⟨hxD,hzD⟩
    · exact Or.inr (Or.inr ⟨hxD,hdw D (admissible_members_meet hF hd hcf) hdc hzD⟩)
  · exact Or.inr (Or.inl ⟨hor.resolve_left hxD,hdy D (admissible_members_meet hF hd hbf) hdc hxD⟩)

/-- A verified substitute for the sharp pair estimate in the graph argument. -/
theorem many_short_cost {n c cost : ℕ} (hn : 2 ≤ n) {F T P Y : Finset (Finset ℕ)}
    (hc : c ∈ Icc 1 n) (hF : Admissible n F)
    (ht : n-1 < P.card + T.card)
    (hP : ∀ A ∈ P, A ∈ F ∧ c ∈ A ∧ A.card = 2)
    (hT : ∀ A ∈ T, A ∈ F ∧ c ∈ A ∧ A.card = 3)
    (hY : Y ⊆ crookedMembers F) (ha : ∀ D ∈ Y, c ∉ D)
    (hpairs : ∀ {x z : ℕ} {S : Finset (Finset ℕ)}, S ⊆ crookedMembers F →
      x ≠ z → (∀ D ∈ S, x ∈ D ∧ z ∈ D) → 6*S.card ≤ cost)
    (hbase : 3*n ≤ cost) :
    6*(P.card + Y.card) ≤ 3*cost+6 := by
  classical
  have hf : Y ⊆ F := hY.trans (filter_subset _ _)
  let C (x z : ℕ) := Y.filter (fun D => x ∈ D ∧ z ∈ D)
  have bound {x z : ℕ} (hx : x ≠ z) : 6*(C x z).card ≤ cost := by
    have h := hpairs
      (show C x z ⊆ crookedMembers F from (filter_subset _ _).trans hY)
      hx (fun _ h => (mem_filter.mp h).2)
    omega
  by_cases hsmall : P.card ≤ 1
  · obtain ⟨x,z,y,w,hxz,hzy,hxw,hcover⟩ := triple_pair_cover hn hc hF (by omega) hT
    have sub : Y ⊆ C x z ∪ C z y ∪ C x w := by
      intro D hd
      simp only [C,mem_union,mem_filter]
      rcases hcover D (hf hd) (ha D hd) with h | h | h <;> tauto
    have h := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) le_rfl))
    have h1 := bound hxz
    have h2 := bound hzy
    have h3 := bound hxw
    omega
  have data A : ∃ x : ℕ, A ∈ P → x ≠ c ∧ A = {c,x} ∧ x ∈ Icc 1 n := by
    by_cases h : A ∈ P
    · obtain ⟨hf',hc',hs⟩ := hP A h
      have he : (A.erase c).card = 1 := by rw [card_erase_of_mem hc',hs]
      obtain ⟨x,hx⟩ := card_eq_one.mp he
      obtain ⟨hne,hxa⟩ := mem_erase.mp (show x ∈ A.erase c by simp [hx])
      exact ⟨x,fun _ => ⟨hne,by rw [← hx,insert_erase hc'],mem_Icc.mpr (hF.1.1.1 A hf' x hxa)⟩⟩
    · exact ⟨0,fun ha' => (h ha').elim⟩
  choose f hdata using data
  have hi : Set.InjOn f P := by
    intro A ha' B hb he
    rw [(hdata A ha').2.1,(hdata B hb).2.1,he]
  have hp : P.card ≤ ((Icc 1 n).erase c).card :=
    card_le_card_of_injOn f (fun A h => mem_erase.mpr ⟨(hdata A h).1,(hdata A h).2.2⟩) hi
  rw [card_erase_of_mem hc,Nat.card_Icc] at hp
  have hit A (h : A ∈ P) D (hd : D ∈ Y) : f A ∈ D := by
    obtain ⟨x,hx⟩ := admissible_members_meet hF (hf hd) (hP A h).1
    rw [(hdata A h).2.1] at hx
    simp only [mem_inter,mem_insert,mem_singleton] at hx
    exact (hx.2.resolve_left (fun he => ha D hd (he ▸ hx.1))) ▸ hx.1
  obtain ⟨A,hA,B,hB,hne⟩ := one_lt_card.mp (by omega : 1 < P.card)
  have hx : f A ≠ f B := fun h => hne (hi hA hB h)
  have sub : Y ⊆ C (f A) (f B) :=
    fun D hd => mem_filter.mpr ⟨hd,hit A hA D hd,hit B hB D hd⟩
  have := (Nat.mul_le_mul_left 6 (card_le_card sub)).trans (bound hx)
  omega

theorem many_short_omitters {c : ℕ} {F T P Y : Finset (Finset ℕ)}
    (hc : c ∈ Icc 1 820) (hF : Admissible 820 F)
    (ht : 819 < P.card + T.card)
    (hP : ∀ A ∈ P, A ∈ F ∧ c ∈ A ∧ A.card = 2)
    (hT : ∀ A ∈ T, A ∈ F ∧ c ∈ A ∧ A.card = 3)
    (hY : Y ⊆ crookedMembers F) (ha : ∀ D ∈ Y, c ∉ D) :
    P.card + Y.card ≤ 3391 := by
  have h := many_short_cost (cost := 6*1130) (by decide) hc hF ht hP hT hY ha
    (fun h => strict_pair_cost (by decide) hF h) (by decide)
  omega

theorem many_short_uniform {n c : ℕ} (hn : 820 ≤ n) {F T P Y : Finset (Finset ℕ)}
    (hc : c ∈ Icc 1 n) (hF : Admissible n F)
    (ht : n-1 < P.card + T.card)
    (hP : ∀ A ∈ P, A ∈ F ∧ c ∈ A ∧ A.card = 2)
    (hT : ∀ A ∈ T, A ∈ F ∧ c ∈ A ∧ A.card = 3)
    (hY : Y ⊆ crookedMembers F) (ha : ∀ D ∈ Y, c ∉ D) :
    2*(P.card + Y.card) ≤ 11*n+2 := by
  have h := many_short_cost (cost := 11*n) (by omega) hc hF ht hP hT hY ha
    (fun h => crooked_fixed_pair_scaled hn hF h) (by omega)
  omega

#print axioms many_short_uniform
#print axioms many_short_omitters
#print axioms triple_pair_cover
end Erdos272.Nonstarred.Cutoff820
