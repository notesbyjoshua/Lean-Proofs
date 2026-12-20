import Nonstarred.Cutoff820.AllOrders.SupportOrder
namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

def contactSum (p : ℕ → ℕ → ℕ) (b t k : ℕ) := ∑ i ∈ range k, p (b-i) t

theorem contact_succ (p : ℕ → ℕ → ℕ) (b t k : ℕ) :
    contactSum p b t (k+1) = p b t + contactSum p (b-1) t k := by
  unfold contactSum
  rw [sum_range_succ',Nat.sub_zero,add_comm]
  simp only [Nat.sub_sub,Nat.add_comm 1]

def contactTotal (p : ℕ → ℕ → ℕ) (n r s : ℕ) :=
  p n s + contactSum p (n-1) (r-1) (r-1)

def ContactPrice (F : Finset (Finset ℕ)) (w : Finset ℕ → ℕ) (p : ℕ → ℕ → ℕ) :=
  ∀ {S U B x t}, S ⊆ crookedMembers F → (∀ A ∈ S, A ⊆ U) → x ∈ U →
    (∀ A ∈ S, x ∈ A) → B ∈ F → x ∉ B → (B ∩ U).card ≤ t → t < U.card →
    ∑ A ∈ S, w A ≤ p U.card t

variable {n r s t x : ℕ} {F S : Finset (Finset ℕ)} {K U B : Finset ℕ}
  {w : Finset ℕ → ℕ} {p : ℕ → ℕ → ℕ}

def Witness (F : Finset (Finset ℕ)) (U : Finset ℕ) (x t : ℕ) :=
  ∃ B ∈ F, x ∉ B ∧ (B ∩ U).card ≤ t

private theorem peel (h : ContactPrice F w p)
    (hs : S ⊆ crookedMembers F) (hu : ∀ A ∈ S, A ⊆ U)
    (hm : ∀ A ∈ S, (A ∩ K).Nonempty)
    (hx : x ∈ K) (hku : K ⊆ U) (ht : t < U.card) (hw : Witness F U x t) :
    ∃ D ⊆ crookedMembers F, (∀ A ∈ D, A ⊆ U.erase x) ∧
      (∀ A ∈ D, (A ∩ K.erase x).Nonempty) ∧
      ∑ A ∈ S, w A ≤ p U.card t + ∑ A ∈ D, w A := by
  obtain ⟨B,hb,ho,hsize⟩ := hw
  let T := S.filter (fun A => x ∈ A)
  have hsub : T ⊆ S := filter_subset _ _
  have hh := h (hsub.trans hs) (fun A ha => hu A (hsub ha)) (hku hx)
    (fun _ ha => (mem_filter.mp ha).2) hb ho hsize ht
  have miss (A) (ha : A ∈ S \ T) : x ∉ A :=
    fun he => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1,he⟩)
  refine ⟨S \ T,sdiff_subset.trans hs,?_,?_,?_⟩
  · intro A ha z hz
    exact mem_erase.mpr ⟨fun e => miss A ha (e ▸ hz),hu A (mem_sdiff.mp ha).1 hz⟩
  · intro A ha
    obtain ⟨z,hz⟩ := hm A (mem_sdiff.mp ha).1
    obtain ⟨hza,hzk⟩ := mem_inter.mp hz
    exact ⟨z,mem_inter.mpr ⟨hza,mem_erase.mpr ⟨fun e => miss A ha (e ▸ hza),hzk⟩⟩⟩
  · have he := sum_sdiff hsub (f := w)
    omega

private theorem contact_tail (h : ContactPrice F w p)
    (hs : S ⊆ crookedMembers F) (hu : ∀ A ∈ S, A ⊆ U)
    (hm : ∀ A ∈ S, (A ∩ K).Nonempty) (hku : K ⊆ U)
    (ht : t+K.card ≤ U.card) (hw : ∀ z ∈ K, Witness F U z t) :
    ∑ A ∈ S, w A ≤ contactSum p U.card t K.card := by
  induction K using Finset.induction_on generalizing S U with
  | empty =>
    have he : S = ∅ := eq_empty_iff_forall_not_mem.mpr fun A ha => by
      have := hm A ha
      simp at this
    simp [he,contactSum]
  | @insert y K hy ih =>
    have hyu := hku (mem_insert_self y K)
    rw [card_insert_of_not_mem hy] at ht ⊢
    obtain ⟨D,hd,hdu,hdm,he⟩ := peel h hs hu hm (mem_insert_self y K) hku
      (by omega : t < U.card) (hw y (mem_insert_self y K))
    rw [erase_insert hy] at hdm
    have sub : K ⊆ U.erase y := fun z hz => mem_erase.mpr
      ⟨fun e => hy (e ▸ hz),hku (mem_insert_of_mem hz)⟩
    have hi := ih hd hdu hdm sub (by rw [card_erase_of_mem hyu]; omega) (by
      intro z hz
      obtain ⟨A,ha,ho,hsize⟩ := hw z (mem_insert_of_mem hz)
      exact ⟨A,ha,ho,(card_le_card (inter_subset_inter (Subset.refl A) (erase_subset y U))).trans hsize⟩)
    rw [card_erase_of_mem hyu] at hi
    rw [contact_succ]
    exact he.trans (Nat.add_le_add_left hi _)

private theorem witness_erase (ha : B ∈ F) (hl : B.card ≤ r) (hx : x ∈ B)
    {z : ℕ} (ho : z ∉ B) (hu : x ∉ U) : Witness F U z (r-1) := by
  have sub : B ∩ U ⊆ B.erase x := by
    intro y hy
    obtain ⟨hy,h⟩ := mem_inter.mp hy
    exact mem_erase.mpr ⟨fun e => hu (e ▸ h),hy⟩
  refine ⟨B,ha,ho,(card_le_card sub).trans ?_⟩
  rw [card_erase_of_mem hx]
  omega

theorem ordered_contacts (hF : Admissible n F) (h : ContactPrice F w p)
    (hr : (shortCore n F r).card ≤ 1) (he : shortCore n F s = ∅)
    (hs : s < n) (hn : 2*r ≤ n) (hk : K ∈ F) (hl : K.card ≤ r) :
    ∑ A ∈ crookedMembers F, w A ≤ p n s + contactSum p (n-1) (r-1) (K.card-1) := by
  obtain ⟨x,hx,y,hy,hxy,⟨B,hb,hbr,hxb,hyb⟩,hw⟩ := support_order hF hr hk
  let U := Icc 1 n
  have hU : U.card = n := by simp [U,Nat.card_Icc]
  have hku : K ⊆ U := fun _ hz => mem_Icc.mpr (hF.1.1.1 _ hk _ hz)
  have hm (A) (ha : A ∈ crookedMembers F) :=
    admissible_members_meet hF (mem_filter.mp ha).1 hk
  have hxw : Witness F U x s := by
    by_contra h'
    have hh : x ∈ shortCore n F s := mem_shortCore.mpr ⟨hku hx,by
      intro A ha ha'
      by_contra ho
      exact h' ⟨A,ha,ho,(card_le_card inter_subset_left).trans ha'⟩⟩
    rw [he] at hh
    exact not_mem_empty _ hh
  obtain ⟨D,hd,hdu,hdm,h₁⟩ := peel h (Subset.refl (crookedMembers F))
    (on_board hF (Subset.refl _)) hm hx hku (by rwa [hU] : s < U.card) hxw
  have hcard : (U.erase x).card = n-1 := by rw [card_erase_of_mem (hku hx),hU]
  have hy' := mem_erase.mpr ⟨hxy.symm,hy⟩
  have sub := erase_subset_erase x hku
  have hr₂ := (row_min hF K hk).trans hl
  obtain ⟨E,he',heu,hem,h₂⟩ := peel h hd hdu hdm hy' sub
    (by omega : r-1 < (U.erase x).card) (witness_erase hb hbr hxb hyb (not_mem_erase _ _))
  have hk₂ := row_min hF K hk
  have hk' : ((K.erase x).erase y).card = K.card-2 := by
    rw [card_erase_of_mem hy',card_erase_of_mem hx]; omega
  have hU' : ((U.erase x).erase y).card = n-2 := by
    rw [card_erase_of_mem (sub hy'),hcard]; omega
  have h₃ := contact_tail (t := r-1) h he' heu hem (erase_subset_erase y sub) (by rw [hU',hk']; omega) (by
    intro z hz
    obtain ⟨hzy,hz⟩ := mem_erase.mp hz
    obtain ⟨hzx,hz⟩ := mem_erase.mp hz
    obtain ⟨A,ha,hl',hm',ho⟩ := hw z hz hzx hzy
    rcases hm' with hm'|hm'
    · exact witness_erase ha hl' hm' ho (fun h => not_mem_erase _ _ (mem_erase.mp h).2)
    · exact witness_erase ha hl' hm' ho (not_mem_erase _ _))
  rw [hU] at h₁
  rw [hcard] at h₂
  rw [hU',hk'] at h₃
  rw [show K.card-1=K.card-2+1 by omega,contact_succ,show n-1-1=n-2 by omega]
  omega

#print axioms ordered_contacts
end Erdos272.Nonstarred.Cutoff820.AllOrders
