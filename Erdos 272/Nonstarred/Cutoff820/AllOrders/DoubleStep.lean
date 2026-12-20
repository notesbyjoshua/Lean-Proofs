import Nonstarred.Cutoff820.AllOrders.PitchPacking
import Nonstarred.Cutoff820.AllOrders.SingleCore
import Nonstarred.Cutoff820.AllOrders.LowClique
namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical
variable {A : Finset ℕ} {c x y z d : ℕ}

theorem other_good (hc : c ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (hyc : y ≠ c) (hzc : z ≠ c) (hyz : y ≠ z)
    (hxy : y ≠ x) (hs : deficiencies A c = {({x,z} : Finset ℕ)}) :
    ∃ P ⊆ A, NonemptyAP P ∧ ({c,y,z} : Finset ℕ) ⊆ P := by
  by_contra! h
  have hm : ({y,z} : Finset ℕ) ∈ deficiencies A c := by
    have sub : ({y,z} : Finset ℕ) ⊆ A.erase c := insert_subset (mem_erase.mpr ⟨hyc,hy⟩)
      (singleton_subset_iff.mpr (mem_erase.mpr ⟨hzc,hz⟩))
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub,card_pair hyz⟩,mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨insert_subset hc (sub.trans (erase_subset _ _)),?_⟩,h⟩⟩
    rw [card_insert_of_not_mem (by simp [hyc.symm,hzc.symm]),card_pair hyz]
  rw [hs,mem_singleton] at hm
  have ht : y ∈ ({x,z} : Finset ℕ) := by rw [← hm]; simp
  simp [hxy,hyz] at ht

theorem gap_unique (hc : c ∈ A) (h : Near A c x) (hz : z ∈ A \ component A c (gapSize c x))
    (hs : deficiencies A c = {({x,z} : Finset ℕ)}) (hy : y ∈ A)
    (he : gapSize c y = gapSize c x) : y = x := by
  have hd := gap_pos h.2.1
  have hne : y ≠ c := by unfold gapSize at *; omega
  have h' : Near A c y := ⟨hy,hne,fun t ht htc => he.le.trans (h.2.2 t ht htc)⟩
  rw [← he] at hz
  have hm := near_defect hc h' hz
  have hcard := (mem_powersetCard.mp (mem_filter.mp hm).1).2
  rw [hs,mem_singleton] at hm
  have ht : y ∈ ({x,z} : Finset ℕ) := by rw [← hm]; simp
  rcases mem_insert.mp ht with e|e
  · exact e
  · rw [mem_singleton] at e
    simp [e] at hcard

theorem second_site (hc : c ∈ A) (h : Near A c x)
    (hz : z ∈ A \ component A c (gapSize c x))
    (hs : deficiencies A c = {({x,z} : Finset ℕ)})
    (hcore : ∀ y ∈ A, y ≠ z → y ∈ component A c (gapSize c x))
    (hsize : 4 ≤ A.card) :
    ∃ y ∈ component A c (gapSize c x), gapSize c y = 2*gapSize c x ∧
      ((x < c ∧ y < c) ∨ (c < x ∧ c < y)) := by
  let d := gapSize c x
  have hd : 0 < d := gap_pos h.2.1
  have hex : ∃ t ∈ A, t ≠ c ∧ t ≠ x ∧ t ≠ z := by
    by_contra! hh
    have sub : A ⊆ {c,x,z} := by
      intro t ht
      simp only [mem_insert,mem_singleton]
      by_cases h₁ : t = c
      · exact Or.inl h₁
      by_cases h₂ : t = x
      · exact Or.inr (Or.inl h₂)
      exact Or.inr (Or.inr (hh t ht h₁ h₂))
    have := (card_le_card sub).trans (card_insert_le _ _)
    have := card_le_two (a := x) (b := z)
    omega
  obtain ⟨t,ht,htc,htx,htz⟩ := hex
  have hline := component_line A c d
  have hr := component_root hc d
  have hm := hcore t ht htz
  have a := hline c hr t hm
  obtain ⟨w,hw,hw',hside⟩ := first_step hline hd hr hm htc
  have ew := gap_unique hc h hz hs (mem_filter.mp hw).1 hw'
  subst w
  have hdist : 2*d ≤ gapSize c t := by
    have hne : gapSize c t ≠ d := fun e => htx (gap_unique hc h hz hs ht e)
    obtain ⟨k,hk⟩ := gap_mod.mp a.residue
    have hk2 : 2 ≤ k := by
      have := gap_pos htc
      by_contra! hh
      interval_cases k <;> simp_all
    rw [hk,mul_comm 2]; exact Nat.mul_le_mul_left d hk2
  change ∃ y ∈ component A c d, gapSize c y = 2*d ∧ _
  unfold gapSize at hdist
  rcases hside with h'|h'
  · have he : c ≡ c-2*d [MOD d] :=
      ((Nat.modEq_iff_dvd' (Nat.sub_le c (2*d))).mpr
        (by rw [show c-(c-2*d) = 2*d by omega]; exact dvd_mul_left _ _)).symm
    exact ⟨_,a.fill (c-2*d) (by omega) (by omega) he,by unfold gapSize; omega,by omega⟩
  · have he : c ≡ c+2*d [MOD d] := by simp [Nat.ModEq]
    exact ⟨_,a.fill (c+2*d) (by omega) (by omega) he,by unfold gapSize; omega,by omega⟩

theorem doubled (hc : c ∈ A) (h : Near A c x)
    (hz : z ∈ A \ component A c (gapSize c x))
    (hs : deficiencies A c = {({x,z} : Finset ℕ)})
    (hy : y ∈ component A c (gapSize c x)) (he : gapSize c y = 2*gapSize c x) :
    z ∈ component A c (2*gapSize c x) := by
  have hd := gap_pos h.2.1
  have hzc : z ≠ c := fun e => (mem_sdiff.mp hz).2 (by rw [e]; exact component_root hc _)
  obtain ⟨P,hp,hap,sub⟩ := other_good hc (mem_filter.mp hy).1 (mem_sdiff.mp hz).1
    (by unfold gapSize at *; omega) hzc (fun e => (mem_sdiff.mp hz).2 (e ▸ hy))
    (by intro e; rw [e] at he; omega) hs
  have hcp : c ∈ P := sub (by simp)
  have hyp : y ∈ P := sub (by simp)
  have hzp : z ∈ P := sub (by simp)
  obtain ⟨e,hpos,hl⟩ := line_of_ap hap
  have hyc : y ≠ c := by unfold gapSize at *; omega
  obtain ⟨t,ht,he',_⟩ := first_step hl hpos hcp hyp hyc
  have hle := h.2.2 t (hp ht) (by unfold gapSize at he'; omega)
  have hne : gapSize c x ≠ e := by
    intro eq
    exact (mem_sdiff.mp hz).2 (by rw [eq]; exact line_component hp hl hcp hzp)
  obtain ⟨q,hq⟩ := gap_mod.mp (hl c hcp y hyp).residue
  have hq1 : q ≤ 1 := by
    by_contra! hh
    have := Nat.mul_le_mul_left e (show 2 ≤ q by omega)
    omega
  have eq : 2*gapSize c x = e := by interval_cases q <;> simp_all
  rw [eq]
  exact line_component hp hl hcp hzp

#print axioms doubled
end Erdos272.Nonstarred.Cutoff820.AllOrders
namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

variable {A B : Finset ℕ} {c x y z w n : ℕ} {F C : Finset (Finset ℕ)}

structure Ticket (A : Finset ℕ) (c x z : ℕ) : Prop where
  near : Near A c x
  out : z ∈ A \ component A c (gapSize c x)
  double : z ∈ component A c (2*gapSize c x)
  witness : ∃ y ∈ component A c (gapSize c x), gapSize c y = 2*gapSize c x ∧ ((x<c ∧ y<c) ∨ (c<x ∧ c<y))

theorem ticket_exists (hs : (deficiencies A c).card = 1)
    (hc : c ∈ A) (ha : ¬NonemptyAP A) (hsize : 4 ≤ A.card) :
    ∃ x z, Ticket A c x z := by
  have hn : (A.erase c).Nonempty := card_pos.mp (by rw [card_erase_of_mem hc]; omega)
  obtain ⟨x,hx,hm⟩ := exists_min_image _ (gapSize c) hn
  obtain ⟨hne,hx⟩ := mem_erase.mp hx
  have h : Near A c x := ⟨hx,hne,fun _ ht he => hm _ (mem_erase.mpr ⟨he,ht⟩)⟩
  obtain ⟨z,hz,he,hcore⟩ := single_support hc ha hs h
  obtain ⟨y,hy,hy',hside⟩ := second_site hc h hz he hcore hsize
  exact ⟨x,z,h,hz,doubled hc h hz he hy hy',y,hy,hy',hside⟩

theorem Ticket.distinct (h : Ticket A c x z) : z ≠ c := by
  intro e
  have ha := (mem_sdiff.mp h.out).1
  exact (mem_sdiff.mp h.out).2 (by rw [e] at *; exact component_root ha _)

theorem Ticket.divides (h : Ticket A c x z) : 2*gapSize c x ∣ gapSize c z :=
  gap_mod.mp (mem_filter.mp h.double).2.residue

theorem Ticket.far (h : Ticket A c x z) : 2*gapSize c x ≤ gapSize c z :=
  Nat.le_of_dvd (gap_pos h.distinct) h.divides

theorem Ticket.long (h : Ticket A c x z) (he : (x < c ↔ z < c)) :
    4*gapSize c x ≤ gapSize c z := by
  have hd := gap_pos h.near.2.1
  obtain ⟨y,hy,hy',hside⟩ := h.witness
  have hne : gapSize c z ≠ 2*gapSize c x := by
    intro hh
    have hzc := h.distinct
    have ht : z = y := by unfold gapSize at *; omega
    exact (mem_sdiff.mp h.out).2 (ht.symm ▸ hy)
  obtain ⟨q,hq⟩ := h.divides
  have hq2 : 2 ≤ q := by
    by_contra! hl
    have := gap_pos h.distinct
    interval_cases q <;> simp_all
  have := Nat.mul_le_mul_left (2*gapSize c x) hq2
  omega
end Erdos272.Nonstarred.Cutoff820.AllOrders

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

variable {A B : Finset ℕ} {c x z w n : ℕ} {F C : Finset (Finset ℕ)}

theorem ticket_le (hF : Admissible n F) (ha : A ∈ F) (hb : B ∈ F)
    (hc : c ∈ A) (hc' : c ∈ B) (a : Ticket A c x z) (b : Ticket B c x w)
    (he : z < c ↔ w < c) (hl : gapSize c z ≤ gapSize c w) : A = B := by
  have h₁ := a.distinct
  have h₂ := b.distinct
  have hz : z ∈ B := by
    unfold gapSize at hl
    exact (mem_filter.mp b.double).2.fill z (by omega) (by omega) (gap_mod.mpr a.divides)
  have h := (mem_filter.mp (near_defect hc a.near a.out)).2
  exact intrinsic_private hF ha hb h
    (insert_subset hc' (insert_subset b.near.1 (singleton_subset_iff.mpr hz)))

def ticketSlot (c x z : ℕ) : ℕ ⊕ ℕ :=
  if x < c ↔ z < c then .inl x else .inr x

def arms (n c k : ℕ) :=
  Icc (c-(c-1)/k) (c-1) ∪ Icc (c+1) (c+(n-c)/k)

theorem arm_mem {k : ℕ} (hc : c ∈ Icc 1 n) (hk : 0 < k) (hx : x ≠ c)
    (hl : x < c → k*gapSize c x ≤ c-1) (hr : c < x → k*gapSize c x ≤ n-c) :
    x ∈ arms n c k := by
  have := mem_Icc.mp hc
  rcases lt_or_gt_of_ne hx with h|h
  · have hle := (Nat.le_div_iff_mul_le hk).mpr ((mul_comm _ _).le.trans (hl h))
    unfold gapSize at hle
    exact mem_union_left _ (mem_Icc.mpr (by omega))
  · have hle := (Nat.le_div_iff_mul_le hk).mpr ((mul_comm _ _).le.trans (hr h))
    unfold gapSize at hle
    exact mem_union_right _ (mem_Icc.mpr (by omega))

theorem arm_size (n c k : ℕ) (hc : 1 ≤ c) :
    (arms n c k).card ≤ (c-1)/k+(n-c)/k := by
  unfold arms
  refine (card_union_le _ _).trans ?_
  rw [Nat.card_Icc,Nat.card_Icc]
  generalize (c-1)/k = a
  generalize (n-c)/k = b
  omega

theorem ticket_mem (hc : c ∈ Icc 1 n) (ha : A ⊆ Icc 1 n) (h : Ticket A c x z) :
    ticketSlot c x z ∈ (arms n c 4).disjSum (arms n c 2) := by
  unfold ticketSlot
  have hz := mem_Icc.mp (ha (mem_sdiff.mp h.out).1)
  have hzc := h.distinct
  split
  next he =>
    have hh := h.long he
    unfold gapSize at hh
    apply inl_mem_disjSum.mpr
    apply arm_mem hc (by decide : 0 < 4) h.near.2.1 <;> unfold gapSize <;> omega
  next =>
    obtain ⟨y,hy,he',ho⟩ := h.witness
    have := mem_Icc.mp (ha (mem_filter.mp hy).1)
    unfold gapSize at he'
    apply inr_mem_disjSum.mpr
    apply arm_mem hc (by decide : 0 < 2) h.near.2.1 <;> unfold gapSize <;> omega

theorem single_bound (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hC : C ⊆ crookedMembers F) (hsize : ∀ A ∈ C, 4 ≤ A.card) (hr : ∀ A ∈ C, c ∈ A) :
    4*(singles C c).card ≤ 3*(n-1) := by
  let S := singles C c
  have sub : S ⊆ C := filter_subset _ _
  have hf : S ⊆ F := sub.trans (hC.trans (filter_subset _ _))
  have data (A) : ∃ x z, A ∈ S → Ticket A c x z := by
    by_cases ha : A ∈ S
    · obtain ⟨x,z,h⟩ := ticket_exists (mem_filter.mp ha).2 (hr A (sub ha))
        (mem_filter.mp (hC (sub ha))).2 (hsize A (sub ha))
      exact ⟨x,z,fun _ => h⟩
    · exact ⟨0,0,fun g => (ha g).elim⟩
  choose f g h using data
  have hh : S.card ≤ ((arms n c 4).disjSum (arms n c 2)).card := by
    apply card_le_card_of_injOn (fun A => ticketSlot c (f A) (g A))
    · intro A ha
      exact ticket_mem hc (fun x hx => mem_Icc.mpr (hF.1.1.1 A (hf ha) x hx)) (h A ha)
    intro A ha B hb he
    change ticketSlot c (f A) (g A) = ticketSlot c (f B) (g B) at he
    have eq : f A = f B ∧ (g A < c ↔ g B < c) := by
      unfold ticketSlot at he
      split_ifs at he with a b b
      · have e := Sum.inl.inj he
        rw [← e] at b
        exact ⟨e,a.symm.trans b⟩
      · have e := Sum.inr.inj he
        rw [← e] at b
        exact ⟨e,by tauto⟩
    have hB : Ticket B c (f A) (g B) := by rw [eq.1]; exact h B hb
    rcases le_total (gapSize c (g A)) (gapSize c (g B)) with hl|hl
    · exact ticket_le hF (hf ha) (hf hb) (hr A (sub ha)) (hr B (sub hb)) (h A ha) hB eq.2 hl
    · exact (ticket_le hF (hf hb) (hf ha) (hr B (sub hb)) (hr A (sub ha)) hB (h A ha) eq.2.symm hl).symm
  rw [card_disjSum] at hh
  have := hh.trans (Nat.add_le_add (arm_size n c 4 (mem_Icc.mp hc).1) (arm_size n c 2 (mem_Icc.mp hc).1))
  have := mem_Icc.mp hc
  change 4*S.card ≤ _
  omega

#print axioms single_bound

theorem sharp_deficiency_budget (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hC : C ⊆ crookedMembers F) (hsize : ∀ A ∈ C, 4 ≤ A.card) (hr : ∀ A ∈ C, c ∈ A) :
    2*C.card + (coveredPairs n c F).card ≤
      (missing (noncentralGround n c) (edges F (noncentralGround n c) c)).card + 3*(n-1)/4 := by
  have := single_bound hF hc hC hsize hr
  have := deficiency_budget hF hC hsize hr
  omega

#print axioms sharp_deficiency_budget
end Erdos272.Nonstarred.Cutoff820.AllOrders

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical
variable {A B : Finset ℕ} {c x z w n : ℕ} {F C : Finset (Finset ℕ)}

/-- Exterior pairs covered by genuine rows through the chosen root. -/
noncomputable def genuinePairs (n c : ℕ) (F : Finset (Finset ℕ)) :=
  ((noncentralGround n c).powersetCard 2).filter fun e =>
    ∃ A ∈ F, NonemptyAP A ∧ insert c e ⊆ A

theorem joint_root (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hC : C ⊆ crookedMembers F) (hsize : ∀ A ∈ C, 4 ≤ A.card) (hr : ∀ A ∈ C, c ∈ A) :
    2*C.card + (genuinePairs n c F).card ≤ (n-1).choose 2 + 3*(n-1)/4 := by
  let U := noncentralGround n c
  let E := edges F U c
  have sub : genuinePairs n c F ⊆ coveredPairs n c F ∪ E := by
    intro e he
    obtain ⟨he,hap⟩ := mem_filter.mp he
    by_cases h : e ∈ E
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨he,h⟩,hap⟩)
  have hle := (card_le_card sub).trans (card_union_le _ _)
  have hm : (missing U E).card + E.card = (n-1).choose 2 := by
    have hu : U.card = n-1 := by
      unfold U noncentralGround
      rw [card_erase_of_mem hc,Nat.card_Icc,Nat.add_sub_cancel]
    rw [missing,card_sdiff_add_card_eq_card (show E ⊆ U.powersetCard 2 from filter_subset _ _),
      card_powersetCard,hu]
  have h : 2*C.card + (coveredPairs n c F).card ≤ (missing U E).card + 3*(n-1)/4 :=
    sharp_deficiency_budget hF hc hC hsize hr
  omega

theorem pitch_with_refund {N H : ℕ} {D : ℕ → Finset (Finset ℕ)}
    (hF : Admissible n F) (hroot : c ∈ Icc 1 n)
    (hC : C ⊆ crookedMembers F) (hs : ∀ A ∈ C, 4 ≤ A.card) (hc : ∀ A ∈ C, c ∈ A)
    (hd : ∀ d ∈ Icc 1 N, ∀ e ∈ D d, Eligible n c F d e)
    {scale K l : ℕ} (G p q : ℕ → ℕ) (hp : Monotone p) (hzero : p 0 = 0)
    (hex : ∀ d ∈ Icc 1 N, 100*G d ≤ l*(D d).card + p (min H (N/d)))
    (hround : ∀ h ∈ Icc 1 H, scale*(p h-p (h-1)) ≤ h*q h)
    (hK : ∑ h ∈ Icc 1 H, q h ≤ K) :
    scale*(100*(∑ d ∈ Icc 1 N, G d) + l*(2*C.card)) ≤
      scale*(l*((missing (noncentralGround n c) (edges F (noncentralGround n c) c)).card +
        3*(n-1)/4)) + N*K := by
  have h := single_bound hF hroot hC hs hc
  exact (pitch_deficiency_sum hF hC hs hc hd G p q hp hzero hex hround hK).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left scale (Nat.mul_le_mul_left l
      (Nat.add_le_add_left (by omega : (singles C c).card ≤ 3*(n-1)/4) _))) _)

#print axioms joint_root
#print axioms pitch_with_refund
end Erdos272.Nonstarred.Cutoff820.AllOrders
