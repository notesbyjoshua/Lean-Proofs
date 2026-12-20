import Nonstarred.Cutoff820.AllOrders.FarPrice
import Nonstarred.Cutoff820.AllOrders.Charge
import Nonstarred.Cutoff820.AllOrders.LabelOverlap

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset Primitive
open scoped Classical
variable {n s c v : ℕ} {F : Finset (Finset ℕ)} {A B : Finset ℕ}

private theorem label_exists (hn : 820 ≤ n) (hF : Admissible n F)
    (hc : c ∈ shortCore n F (s-1)) (hl : 729*n ≤ 400*s^2)
    (hp : Pivot F v) (ha : A ∈ underpaid s c F) :
    ∃ P a b d z, NearLabel A P a b d z v ∧ d ≤ n/37 := by
  obtain ⟨hf,hs,hm,hd,_⟩ := underpaid_one hn hc hl ha
  obtain ⟨L⟩ := layout_of_deficit (nonempty_iff_ne_empty.mpr (hF.1.2 A hf)) hd.le
  have h := L.isCore
  have hloss : (A \ L.core).card = 1 := by
    rw [card_sdiff h.sub]
    unfold deficit at hd
    have := h.loss
    rw [card_sdiff h.sub] at this
    have hne : L.core.Nonempty := by
      apply card_pos.mp
      omega
    obtain ⟨x,hx⟩ := hne
    have hle : L.core.card ≤ longest A :=
      le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr h.sub,
        full_track_ap h.pos le_rfl hx (h.line x hx)⟩)
    omega
  have hk : 38 ≤ L.core.card := by
    have := card_sdiff_add_card_eq_card h.sub
    omega
  obtain ⟨z,hz⟩ := card_eq_one.mp hloss
  have he : z ∈ A \ L.core := by rw [hz]; simp
  have heq : insert z L.core = A := by
    apply Subset.antisymm (insert_subset (mem_sdiff.mp he).1 h.sub)
    intro x hx
    by_cases hx' : x ∈ L.core
    · exact mem_insert_of_mem hx'
    have hxx := mem_sdiff.mpr (And.intro hx hx')
    rw [hz,mem_singleton] at hxx
    exact mem_insert.mpr (Or.inl hxx)
  have near : NearSite L.core z L.pitch := by
    apply Classical.byContradiction
    intro hfar
    have ht := Erdos272.Nonstarred.Cutoff820.AllOrders.far_price h.line h.pos (mem_sdiff.mp he).2 hk hfar
    rw [heq] at ht
    have hh : 5*(intrinsic A).card < 2*s^2 := (mem_filter.mp ha).2
    have := card_sdiff_add_card_eq_card h.sub
    have := Nat.pow_le_pow_left (show s ≤ L.core.card+1 by omega) 2
    omega
  let b := L.start+(L.core.card-1)*L.pitch
  have hd := h.pos
  have hw : L.start+37*L.pitch ≤ b :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : 37 ≤ L.core.card-1)) _
  have hb : Base L.core L.start b L.pitch := by
    refine ⟨hd,by simp [b],by omega,?_⟩
    intro x
    rw [L.rep]
    constructor
    · rintro ⟨i,hi,rfl⟩
      have := Nat.mul_le_mul_right L.pitch (show i ≤ L.core.card-1 by omega)
      unfold b
      exact ⟨by omega,by omega,by simp [Nat.ModEq]⟩
    · rintro ⟨h₁,h₂,h₃⟩
      obtain ⟨i,hi⟩ := (Nat.modEq_iff_dvd' h₁).mp h₃
      rw [mul_comm] at hi
      unfold b at h₂
      have := (Nat.mul_le_mul_right_iff hd).mp (show i*L.pitch ≤ (L.core.card-1)*L.pitch by omega)
      exact ⟨i,by omega,by omega⟩
  obtain ⟨x,hx,hzx,h₁,h₂⟩ := near
  obtain ⟨hx₁,hx₂,hx₃⟩ := (hb.mem _).mp hx
  have all (t) (ht : t ∈ A) : L.start ≤ t+5*L.pitch ∧ t ≤ b+5*L.pitch ∧
      L.start ≡ t [MOD L.pitch] := by
    rw [← heq] at ht
    rcases mem_insert.mp ht with rfl|ht
    · exact ⟨by omega,by omega,hx₃.trans hzx.symm⟩
    obtain ⟨ht₁,ht₂,ht₃⟩ := (hb.mem _).mp ht
    exact ⟨by omega,by omega,ht₃⟩
  obtain ⟨i,hi,j,hj,hiv,hvj⟩ := hp _ hf
  have := (all i hi).1
  have := (all j hj).2.1
  have := (hF.1.1.1 _ hf _ (h.sub hb.ends.2.2)).2
  exact ⟨L.core,L.start,b,L.pitch,z,⟨h,hb,hw,he,⟨by omega,by omega⟩,by omega,by omega,
    fun t ht => (all t ht).2.2⟩,by omega⟩

/-- The two parts of the pivot split, two sides and five possible residue
classes of the label index cost at most twenty rows for each pitch. -/
theorem underpaid_count (hn : 820 ≤ n) (hF : Admissible n F)
    (hc : c ∈ shortCore n F (s-1)) (hl : 729*n ≤ 400*s^2) :
    5*(underpaid s c F).card ≤ 3*n := by
  obtain ⟨v,_,hp⟩ := span_pivot hF
  have info (A) : ∃ P a b d z, A ∈ underpaid s c F → NearLabel A P a b d z v ∧ d ≤ n/37 := by
    by_cases ha : A ∈ underpaid s c F
    · obtain ⟨P,a,b,d,z,h⟩ := label_exists hn hF hc hl hp ha
      exact ⟨P,a,b,d,z,fun _ => h⟩
    · exact ⟨∅,0,0,0,0,fun hh => (ha hh).elim⟩
  choose P a b d z h using info
  let code := fun A => (d A,if a A+7*d A ≤ v then 1 else 0,
    if z A < a A then 1 else 0,z A/d A%5)
  have he : (underpaid s c F).card ≤ (Icc 1 (n/37) ×ˢ range 2 ×ˢ range 2 ×ˢ range 5).card := by
    apply card_le_card_of_injOn code
    · intro A ha
      obtain ⟨hA,h₁⟩ := h A ha
      have := hA.core.pos
      simp only [code,mem_product,mem_range,mem_Icc]
      split_ifs <;> omega
    · intro A ha B hb he
      by_contra hab
      simp only [code,Prod.mk.injEq] at he
      obtain ⟨hd,hg,ho,hr⟩ := he
      have hA := (h A ha).1
      have hB := (h B hb).1
      rw [← hd] at hB hg hr
      have hf : underpaid s c F ⊆ F := (filter_subset _ _).trans
        ((filter_subset _ _).trans (filter_subset _ _))
      exact label_unique hA hB (by split_ifs at hg <;> omega)
        (by split_ifs at ho <;> omega) hr (hF.1.1.2 A (hf ha) B (hf hb) hab)
  simp only [card_product,card_range,Nat.card_Icc] at he
  omega

theorem omitter_charge (hn : 820 ≤ n) (hF : Admissible n F)
    (hc : c ∈ shortCore n F (s-1)) (hl : 729*n ≤ 400*s^2) :
    OmitterCharge n s c F :=
  charge_of_count hn hc hl (underpaid_count hn hF hc hl)

theorem few_middle (hn : 820 ≤ n) (hF : Admissible n F)
    (hfew : (shortRows F).card ≤ n-1) (hc : c ∈ shortCore n F (s-1))
    (hb : B ∈ F) (ho : c ∉ B) (hsize : B.card = s)
    (hl : 729*n ≤ 400*s^2) (hu : 2*s^2 ≤ 5*n) : F.card ≤ n.choose 2 :=
  few_of_count hn hF hfew hc hb ho hsize hl hu (underpaid_count hn hF hc hl)

#print axioms underpaid_count
#print axioms omitter_charge
#print axioms few_middle
end Erdos272.Nonstarred.Cutoff820.AllOrders
