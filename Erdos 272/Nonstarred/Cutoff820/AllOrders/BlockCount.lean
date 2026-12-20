import Nonstarred.Cutoff820.AllOrders.LowClique
import Nonstarred.Cutoff820.AllOrders.PricePartitions
namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

def block (a d t : ℕ) := (range t).image (fun i => a+i*d)
theorem block_card (a t : ℕ) {d : ℕ} (hd : 0 < d) : (block a d t).card = t := by
  unfold block
  rw [card_image_of_injective,card_range]
  exact fun _ _ h => (Nat.mul_left_inj hd.ne').mp (Nat.add_left_cancel h)

variable {n b u a d : ℕ} {F C : Finset (Finset ℕ)} {P Q A : Finset ℕ}

theorem block_shared (hd : 0 < d) (hp : block a d (u+2) ⊆ P)
    (hq : block a d (u+2) ⊆ Q) : SharedBlock P Q d u := by
  have sub := subset_inter hp hq
  have hh := card_le_card sub
  rw [block_card _ _ hd] at hh
  exact ⟨by omega,a,sub (mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩),
    sub (mem_image.mpr ⟨1,mem_range.mpr (by omega),by simp⟩)⟩

structure Layout (A : Finset ℕ) (u : ℕ) where
  start : ℕ
  pitch : ℕ
  core : Finset ℕ
  isCore : CoreAt A core pitch u
  rep : ∀ x, x ∈ core ↔ ∃ i < core.card, x = start+i*pitch

theorem layout_of_deficit (hn : A.Nonempty) (hu : deficit A ≤ u) :
    Nonempty (Layout A u) := by
  have hne : (A.powerset.filter NonemptyAP).Nonempty := by
    obtain ⟨x,hx⟩ := hn
    exact ⟨{x},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx),
      nonemptyAP_of_card_le_two ⟨x,by simp⟩ (by simp)⟩⟩
  obtain ⟨P,hp,hk⟩ := exists_mem_eq_sup _ hne Finset.card
  change longest A = P.card at hk
  obtain ⟨hs,a,d,k,hd,_,hr⟩ := mem_filter.mp hp
  have hsub := mem_powerset.mp hs
  have he : (range k).image (fun i => a+i*d) = P := by
    ext x
    simp only [hr,mem_image,mem_range]
    exact exists_congr (fun _ => and_congr_right (fun _ => eq_comm))
  have hc : P.card = k := by
    rw [← he,card_image_of_injective,card_range]
    exact fun _ _ h => (Nat.mul_left_inj hd.ne').mp (Nat.add_left_cancel h)
  refine ⟨⟨a,d,P,⟨hsub,hd,?_,hk.le,?_⟩,by rwa [hc]⟩⟩
  · intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := (hr x).mp hx
    obtain ⟨j,hj,rfl⟩ := (hr y).mp hy
    have hm (r : ℕ) : a ≡ a+r*d [MOD d] := by simp [Nat.ModEq]
    refine ⟨dvd_refl _,(hm i).symm.trans (hm j),?_⟩
    intro z hl hh hz
    have hlo : a ≤ z := by omega
    have := Nat.mul_lt_mul_of_pos_right hi hd
    have := Nat.mul_lt_mul_of_pos_right hj hd
    obtain ⟨l,e⟩ := (Nat.modEq_iff_dvd' hlo).mp ((hm i).trans hz)
    rw [mul_comm] at e
    exact (hr z).mpr ⟨l,(Nat.mul_lt_mul_right hd).mp (by omega),by omega⟩
  · rw [card_sdiff hsub,← hk]
    exact hu

def windows (n b u : ℕ) :=
  (Icc 1 ((n-1)/(b-u-1))).sigma fun d => Icc 1 (n-(u+1)*d)
def windowCap (n b u : ℕ) :=
  (∑ d ∈ Icc 1 ((n-1)/(b-u-1)), (n-(u+1)*d)) * (n-(u+2))

theorem Layout.windows_lower (L : Layout A u) (ha : A ⊆ Icc 1 n)
    (hb : 2*u+2 ≤ b) (hs : b ≤ A.card) :
    b-2*u-1 ≤ ((windows n b u).filter (fun p =>
      L.pitch = p.1 ∧ block p.2 p.1 (u+2) ⊆ L.core)).card := by
  have hd := L.isCore.pos
  have loss := L.isCore.loss
  rw [card_sdiff L.isCore.sub] at loss
  have term (i) (hi : i < L.core.card) :=
    mem_Icc.mp (ha (L.isCore.sub ((L.rep _).mpr ⟨i,hi,rfl⟩)))
  have h₀ := (term 0 (by omega)).1
  simp only [zero_mul,add_zero] at h₀
  have h₁ := (term (b-u-1) (by omega)).2
  rw [← card_range (b-2*u-1)]
  apply card_le_card_of_injOn (fun i => (⟨L.pitch,L.start+i*L.pitch⟩ : Σ _ : ℕ, ℕ))
  · intro i hi
    have h := mem_range.mp hi
    have hh := (term (i+(u+1)) (by omega)).2
    rw [Nat.add_mul] at hh
    simp only [mem_filter,windows,mem_sigma,mem_Icc,true_and]
    refine ⟨⟨⟨hd,?_⟩,by omega⟩,?_⟩
    · exact (Nat.le_div_iff_mul_le (by omega : 0 < b-u-1)).mpr (by rw [mul_comm]; omega)
    · intro z hz
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      have := mem_range.mp hj
      exact (L.rep _).mpr ⟨i+j,by omega,by rw [Nat.add_mul,add_assoc]⟩
  · intro i _ j _ he
    have eq := congrArg (fun p : Σ _ : ℕ, ℕ => p.2) he
    exact (Nat.mul_left_inj hd.ne').mp (Nat.add_left_cancel eq)

#print axioms Layout.windows_lower
end Erdos272.Nonstarred.Cutoff820.AllOrders
