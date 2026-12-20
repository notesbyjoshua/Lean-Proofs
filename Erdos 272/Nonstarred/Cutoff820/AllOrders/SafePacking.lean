import Nonstarred.Cutoff820.AllOrders.GridSupply
import Nonstarred.Cutoff820.AllOrders.Compensate
import Nonstarred.NearStarLean.GlobalCatalogue
namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Primitive
open Finset
open scoped Classical

variable {n c d Z : ℕ} {F Q : Finset (Finset ℕ)}

def cutIndex (Z d : ℕ) := (Z+d-1)/d

theorem cut_iff (hd : 0 < d) (Z i : ℕ) : cutIndex Z d ≤ i ↔ Z ≤ d*i := by
  rw [cutIndex,← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hd,Nat.succ_mul,mul_comm i d]
  omega

theorem cut_int (hd : 0 < d) (Z : ℕ) {i : ℤ} (hi : 0 ≤ i) :
    (cutIndex Z d : ℤ) ≤ i ↔ (Z : ℤ) ≤ (d : ℤ)*i := by
  rw [← Int.toNat_of_nonneg hi]
  exact_mod_cast cut_iff hd Z i.toNat

/-- Every counted enclosure is on the positive arm and encloses an omitter
through the chosen common pivot. -/
def PivotEnclosures (F Q : Finset (Finset ℕ)) (c Z : ℕ) :=
  ∀ e ∈ Q, ∃ s t l r, e = ({s,t} : Finset ℕ) ∧ Icc l r ∈ F ∧
    c < s ∧ s < l ∧ l ≤ c+Z ∧ c+Z ≤ r ∧ r < t

theorem no_enclosure (hF : Admissible n F) (hd : 0 < d) (hq : PivotEnclosures F Q c Z)
    {z : ℤ × ℤ} (hz : z ∈ usable (cutIndex Z d) (apSlots n c F d)) :
    affinePair c d z ∉ Q := by
  obtain ⟨hz,hs⟩ := mem_filter.mp hz
  obtain ⟨hbad,hx,hy,_⟩ := apSlot_realized hd hz
  have hp : 0 < (d : ℤ) := by exact_mod_cast hd
  have hxy : affinePoint c d z.1 < affinePoint c d z.2 := by
    exact_mod_cast (show (affinePoint c d z.1 : ℤ) < (affinePoint c d z.2 : ℤ) by
      rw [hx,hy]; exact add_lt_add_left (mul_lt_mul_of_pos_left hbad.1 hp) _)
  intro he
  obtain ⟨s,t,l,r,eq,hi,hcs,hsl,hl,hr,hrt⟩ := hq _ he
  have h₁ : s ∈ affinePair c d z := by rw [eq]; simp
  have h₂ : t ∈ affinePair c d z := by rw [eq]; simp
  simp only [affinePair,mem_insert,mem_singleton] at h₁ h₂
  have hxs : affinePoint c d z.1 = s := by omega
  have hyt : affinePoint c d z.2 = t := by omega
  rw [hxs] at hx
  rw [hyt] at hy
  have hpos : 0 < z.1 := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hp.le h
    omega
  have hlt : z.1 < cutIndex Z d := by
    rw [← not_le,cut_int hd Z hpos.le]
    omega
  have hge : (cutIndex Z d : ℤ) ≤ z.2 := by
    rw [cut_int hd Z (hpos.trans hbad.1).le]
    omega
  have hadj := hs hpos hlt hge
  rw [hadj,mul_add,mul_one] at hy
  obtain ⟨p,hp',_⟩ := mem_biUnion.mp hz
  obtain ⟨_,_,hc,ha⟩ := mem_filter.mp hp'
  obtain ⟨u,hu⟩ := admissible_members_meet hF ha hi
  obtain ⟨hm,hu⟩ := mem_inter.mp hu
  obtain ⟨j,_,hj⟩ := mem_image.mp hm
  obtain ⟨hu₁,hu₂⟩ := mem_Icc.mp hu
  have hu' : (u : ℤ) = (c : ℤ) + d*((j : ℤ)-p.1) := by
    rw [← hj,Nat.cast_add,Nat.cast_sub hc,Nat.cast_mul,Nat.cast_mul]
    ring
  rcases le_or_gt ((j : ℤ)-p.1) z.1 with h|h
  · have := mul_le_mul_of_nonneg_left h hp.le
    omega
  · have := mul_le_mul_of_nonneg_left (show z.1+1 ≤ (j : ℤ)-p.1 by omega) hp.le
    rw [mul_add,mul_one] at this
    omega

theorem safe_packing (hF : Admissible n F) (hq : PivotEnclosures F Q c Z) :
    (∑ d ∈ apSteps n, (usable (cutIndex Z d) (apSlots n c F d)).card) ≤
    (coveredPairs n c F \ Q).card := by
  rw [← card_sigma]
  apply card_le_card_of_injOn (fun p : Σ _ : ℕ, ℤ × ℤ => affinePair c p.1 p.2)
  · rintro ⟨d,z⟩ hp
    obtain ⟨hd,hz⟩ := mem_sigma.mp hp
    have hm : affinePair c d z ∈ globalAPCharges n c F :=
      mem_image.mpr ⟨⟨d,z⟩,mem_sigma.mpr ⟨hd,(mem_filter.mp hz).1⟩,rfl⟩
    obtain ⟨he,_,hn,A,ha,hap,hsub⟩ := globalAPCharge_spec hF hm
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨he,?_⟩,
      A,(mem_filter.mp (mem_filter.mp ha).1).1,hap,hsub⟩,
      no_enclosure hF (mem_Icc.mp hd).1 hq hz⟩
    exact fun h => hn (mem_filter.mp h).2
  · apply (globalAPCharges_injOn (c := c) hF).mono
    intro p hp
    obtain ⟨hd,hz⟩ := mem_sigma.mp hp
    exact mem_sigma.mpr ⟨hd,(mem_filter.mp hz).1⟩

#print axioms safe_packing
end Erdos272.Nonstarred.Cutoff820.AllOrders.Primitive
