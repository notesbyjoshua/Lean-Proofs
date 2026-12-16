import Nonstarred.RefinedSieveLean.Primitive
import Nonstarred.RefinedSieveLean.SlotGeometry

namespace Erdos272.Nonstarred

open Finset
open scoped BigOperators

def rootedWindowPairs (n c : ℕ) (F : Finset (Finset ℕ)) (d : ℕ) : Finset (ℤ × ℤ) :=
  windowPrimitivePairs (rootedLeft n c F d) (rootedRight n c F d)

def rootedWindowCatalogue (n c : ℕ) (F : Finset (Finset ℕ)) :
    Finset (Sigma fun _ : ℕ => ℤ × ℤ) :=
  (apSteps n).sigma (rootedWindowPairs n c F)

def rootedWindowImage (n c : ℕ) (F : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  (rootedWindowCatalogue n c F).image fun p => affinePair c p.1 p.2

theorem mem_rooted_window_pair {n c d : ℕ} {F : Finset (Finset ℕ)} {w : ℤ × ℤ}
    (hw : w ∈ rootedWindowPairs n c F d) :
    w.1 < w.2 ∧ w.1 ≠ 0 ∧ w.2 ≠ 0 ∧
      -(rootedLeft n c F d : ℤ) ≤ w.1 ∧ w.2 ≤ (rootedRight n c F d : ℤ) ∧
      w.1.natAbs.Coprime w.2.natAbs := by
  obtain ⟨hmem,horder⟩ := mem_filter.mp hw
  obtain ⟨hbox,hcp⟩ := mem_filter.mp hmem
  obtain ⟨hx,hy⟩ := mem_product.mp hbox
  obtain ⟨h₁,hlo⟩ := mem_erase.mp hx
  obtain ⟨h₂,hhi⟩ := mem_erase.mp hy
  exact ⟨horder,h₁,h₂,(mem_Icc.mp hlo).1,(mem_Icc.mp hhi).2,hcp⟩

theorem rooted_window_endpoint_bounds {n c d : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F) (hc : c ∈ Icc 1 n) (hd : 0 < d) :
    rootedLeft n c F d*d+1 ≤ c ∧ c+rootedRight n c F d*d ≤ n := by
  have hL : rootedLeft n c F d ≤ (c-1)/d := by
    apply Finset.sup_le
    intro p hp
    exact (Nat.le_div_iff_mul_le hd).mpr (by have := (rooted_cell_ground_bounds hF hp).1; omega)
  have hR : rootedRight n c F d ≤ (n-c)/d := by
    apply Finset.sup_le
    intro p hp
    exact (Nat.le_div_iff_mul_le hd).mpr (by have := (rooted_cell_ground_bounds hF hp).2; omega)
  have h₁ := (Nat.le_div_iff_mul_le hd).mp hL
  have h₂ := (Nat.le_div_iff_mul_le hd).mp hR
  obtain ⟨hc₁,hc₂⟩ := mem_Icc.mp hc
  omega

theorem affinePoint_window_spec {n c d : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F) (hc : c ∈ Icc 1 n) (hd : 0 < d) {x : ℤ}
    (hlo : -(rootedLeft n c F d : ℤ) ≤ x) (hhi : x ≤ (rootedRight n c F d : ℤ)) :
    (affinePoint c d x : ℤ) = (c : ℤ)+(d : ℤ)*x ∧ affinePoint c d x ∈ Icc 1 n := by
  obtain ⟨hl,hr⟩ := rooted_window_endpoint_bounds hF hc hd
  have hd₀ : 0 ≤ (d : ℤ) := by positivity
  have h₁ := mul_le_mul_of_nonneg_left hlo hd₀
  have h₂ := mul_le_mul_of_nonneg_left hhi hd₀
  have hl' : (rootedLeft n c F d : ℤ)*(d : ℤ)+1 ≤ c := by exact_mod_cast hl
  have hr' : (c : ℤ)+(rootedRight n c F d : ℤ)*(d : ℤ) ≤ n := by exact_mod_cast hr
  rw [mul_neg, mul_comm (d : ℤ) (rootedLeft n c F d : ℤ)] at h₁
  rw [mul_comm (d : ℤ) (rootedRight n c F d : ℤ)] at h₂
  have h : 0 ≤ (c : ℤ)+(d : ℤ)*x := by omega
  have he : (affinePoint c d x : ℤ) = (c : ℤ)+(d : ℤ)*x := Int.toNat_of_nonneg h
  exact ⟨he,mem_Icc.mpr ⟨by omega,by omega⟩⟩

theorem rooted_window_image_spec {n c d : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F) (hc : c ∈ Icc 1 n) (hd : 0 < d) {w : ℤ × ℤ}
    (hw : w ∈ rootedWindowPairs n c F d) :
    affinePoint c d w.1 < affinePoint c d w.2 ∧
      affinePair c d w ∈ (noncentralGround n c).powersetCard 2 ∧
      (affinePoint c d w.1 : ℤ) = (c : ℤ)+(d : ℤ)*w.1 ∧
      (affinePoint c d w.2 : ℤ) = (c : ℤ)+(d : ℤ)*w.2 ∧
      Int.gcd ((affinePoint c d w.1 : ℤ)-c) ((affinePoint c d w.2 : ℤ)-c) = d := by
  obtain ⟨hord,hx,hy,hlo,hhi,hcp⟩ := mem_rooted_window_pair hw
  obtain ⟨h₁,hg₁⟩ := affinePoint_window_spec hF hc hd hlo (hord.le.trans hhi)
  obtain ⟨h₂,hg₂⟩ := affinePoint_window_spec hF hc hd (hlo.trans hord.le) hhi
  have hd' : 0 < (d : ℤ) := by exact_mod_cast hd
  have horder : affinePoint c d w.1 < affinePoint c d w.2 := by
    have h := mul_lt_mul_of_pos_left hord hd'
    omega
  have hn {x : ℤ} (h : (affinePoint c d x : ℤ) = (c : ℤ)+(d : ℤ)*x) (hx : x ≠ 0) :
      affinePoint c d x ≠ c := by
    intro he
    rw [he] at h
    exact (mul_ne_zero hd'.ne' hx) (by omega)
  refine ⟨horder,mem_powersetCard.mpr ⟨?_,card_pair horder.ne⟩,h₁,h₂,?_⟩
  · intro x hxmem
    simp only [affinePair,mem_insert,mem_singleton] at hxmem
    rcases hxmem with rfl | rfl
    · exact mem_erase.mpr ⟨hn h₁ hx,hg₁⟩
    · exact mem_erase.mpr ⟨hn h₂ hy,hg₂⟩
  · rw [h₁,h₂,add_sub_cancel_left,add_sub_cancel_left,Int.gcd_mul_left,Int.natAbs_natCast]
    change d*(w.1.natAbs.gcd w.2.natAbs) = d
    rw [show w.1.natAbs.gcd w.2.natAbs = 1 from hcp,Nat.mul_one]

theorem rooted_window_map_injective {n c : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F) (hc : c ∈ Icc 1 n) :
    Set.InjOn (fun p : Sigma (fun _ : ℕ => ℤ × ℤ) => affinePair c p.1 p.2)
      (↑(rootedWindowCatalogue n c F) : Set (Sigma fun _ : ℕ => ℤ × ℤ)) := by
  rintro ⟨d,w⟩ hw ⟨e,v⟩ hv he
  obtain ⟨hd,hw⟩ := mem_sigma.mp hw
  obtain ⟨he',hv⟩ := mem_sigma.mp hv
  have hd' : 0 < d := (mem_Icc.mp hd).1
  have he'' : 0 < e := (mem_Icc.mp he').1
  obtain ⟨hxy,_,hx,hy,hg⟩ := rooted_window_image_spec hF hc hd' hw
  obtain ⟨hzv,_,hz,ht,hg'⟩ := rooted_window_image_spec hF hc he'' hv
  let x := affinePoint c d w.1
  let y := affinePoint c d w.2
  let z := affinePoint c e v.1
  let t := affinePoint c e v.2
  change ({x,y} : Finset ℕ) = {z,t} at he
  have h₁ : x ∈ ({z,t} : Finset ℕ) := he ▸ mem_insert_self _ _
  have h₂ : y ∈ ({z,t} : Finset ℕ) := he ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert,mem_singleton] at h₁ h₂
  change x < y at hxy
  change z < t at hzv
  have h₃ : x = z := by omega
  have h₄ : y = t := by omega
  change Int.gcd ((x : ℤ)-c) ((y : ℤ)-c) = d at hg
  change Int.gcd ((z : ℤ)-c) ((t : ℤ)-c) = e at hg'
  have hde : d = e := hg.symm.trans (by rw [h₃,h₄]; exact hg')
  change (x : ℤ) = (c : ℤ)+(d : ℤ)*w.1 at hx
  change (y : ℤ) = (c : ℤ)+(d : ℤ)*w.2 at hy
  change (z : ℤ) = (c : ℤ)+(e : ℤ)*v.1 at hz
  change (t : ℤ) = (c : ℤ)+(e : ℤ)*v.2 at ht
  have hx' : (x : ℤ) = z := by exact_mod_cast h₃
  have hy' : (y : ℤ) = t := by exact_mod_cast h₄
  have hd₀ : (d : ℤ) ≠ 0 := by exact_mod_cast hd'.ne'
  have hwv : w = v := by
    apply Prod.ext
    · apply mul_left_cancel₀ hd₀
      rw [← hde] at hz
      exact add_left_cancel (hx.symm.trans (hx'.trans hz))
    · apply mul_left_cancel₀ hd₀
      rw [← hde] at ht
      exact add_left_cancel (hy.symm.trans (hy'.trans ht))
  exact Sigma.ext hde (heq_of_eq hwv)

#print axioms rooted_window_map_injective

end Erdos272.Nonstarred
