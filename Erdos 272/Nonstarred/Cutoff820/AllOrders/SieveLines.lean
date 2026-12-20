import Nonstarred.Cutoff820.AllOrders.Intrinsic
namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical
variable {A P T : Finset ℕ} {z d g p : ℕ}

def Line (P : Finset ℕ) (d : ℕ) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, Track P x x d d y

theorem line_of_ap (hp : NonemptyAP P) : ∃ d, 0 < d ∧ Line P d := by
  obtain ⟨a,d,k,hd,_,hr⟩ := hp
  refine ⟨d,hd,?_⟩
  intro x hx y hy
  obtain ⟨i,hi,rfl⟩ := (hr x).mp hx
  obtain ⟨j,hj,rfl⟩ := (hr y).mp hy
  have hm (r : ℕ) : a ≡ a+r*d [MOD d] := by simp [Nat.ModEq]
  refine ⟨dvd_refl _,(hm i).symm.trans (hm j),?_⟩
  intro s hl hu hs
  have hlo : a ≤ s := by omega
  have hi' := Nat.mul_lt_mul_of_pos_right hi hd
  have hj' := Nat.mul_lt_mul_of_pos_right hj hd
  obtain ⟨l,he⟩ := (Nat.modEq_iff_dvd' hlo).mp ((hm i).trans hs)
  rw [mul_comm] at he
  exact (hr s).mpr ⟨l,(Nat.mul_lt_mul_right hd).mp (by omega),by omega⟩

noncomputable def component (A : Finset ℕ) (z g : ℕ) :=
  A.filter (fun x => Track A z z g g x)

theorem component_line (A : Finset ℕ) (z g : ℕ) : Line (component A z g) g := by
  intro x hx y hy
  have a : Track A z z g g x := (mem_filter.mp hx).2
  have b : Track A z z g g y := (mem_filter.mp hy).2
  refine ⟨dvd_refl _,a.residue.symm.trans b.residue,?_⟩
  intro t ht hu hm
  have h := a.residue.trans hm
  have aux (w) (hw : min z (min x y) ≤ w) (hv : w ≤ max z (max x y))
      (hr : z ≡ w [MOD g]) : w ∈ A := by
    by_cases hh : min z x ≤ w ∧ w ≤ max z x
    · exact a.fill w hh.1 hh.2 hr
    · exact b.fill w (by omega) (by omega) hr
  exact mem_filter.mpr ⟨aux t (by omega) (by omega) h,dvd_refl _,h,
    fun w hw hv => aux w (by omega) (by omega)⟩

theorem component_root (hz : z ∈ A) (g : ℕ) : z ∈ component A z g := by
  exact mem_filter.mpr ⟨hz,dvd_refl _,Nat.ModEq.refl _,fun x hl hu _ =>
    (show x = z by omega).symm ▸ hz⟩

theorem component_cap (hz : z ∈ A) (hg : 0 < g) :
    (component A z g).card ≤ longest A := by
  have hr := component_root hz g
  have hp := full_track_ap hg le_rfl hr (component_line A z g z hr)
  exact le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),hp⟩)

theorem component_contains (ht : T ⊆ A) (hl : Line T d) (hz : z ∈ T)
    (hd : d ∣ g) (hr : ∀ x ∈ T, z ≡ x [MOD g]) : T ⊆ component A z g := by
  intro x hx
  have h := hl z hz x hx
  exact mem_filter.mpr ⟨ht hx,dvd_refl _,hr x hx,
    fun t a b r => ht (h.fill t a b (r.of_dvd hd))⟩

theorem spacing (hl : Line P d) (hd : 0 < d) (hp : 0 < p) (hs : T ⊆ P)
    (hr : ∀ x ∈ T, ∀ y ∈ T, x ≡ y [MOD d*p]) :
    T.card ≤ (P.card+p-1)/p := by
  rcases T.eq_empty_or_nonempty with he|hn
  · simp [he]
  let a := T.min' hn
  let b := T.max' hn
  have ha : a ∈ T := min'_mem _ _
  have hb : b ∈ T := max'_mem _ _
  have hmin (t) (ht : t ∈ T) : a ≤ t := min'_le _ t ht
  have hmax (t) (ht : t ∈ T) : t ≤ b := le_max' _ t ht
  have eq (t) (ht : t ∈ T) : (t-a)/(d*p)*(d*p) = t-a :=
    Nat.div_mul_cancel ((Nat.modEq_iff_dvd' (hmin t ht)).mp (hr a ha t ht))
  have hc : (b-a)/d + 1 ≤ P.card := by
    rw [← card_range ((b-a)/d+1)]
    apply card_le_card_of_injOn (fun i => a+i*d)
    · intro i hi
      have := (Nat.le_div_iff_mul_le hd).mp (Nat.le_of_lt_succ (mem_range.mp hi))
      have := hmin b hb
      exact (hl a (hs ha) b (hs hb)).fill _ (by omega) (by omega) (by simp [Nat.ModEq])
    · intro i _ j _ he
      exact (Nat.mul_right_cancel hd) (Nat.add_left_cancel he)
  rw [← card_range ((P.card+p-1)/p)]
  apply card_le_card_of_injOn (fun t => (t-a)/(d*p))
  · intro t ht
    apply mem_range.mpr
    have hv : (t-a)/(d*p)*p ≤ (b-a)/d := by
      apply (Nat.le_div_iff_mul_le hd).mpr
      rw [mul_assoc,mul_comm p d,eq t ht]
      exact Nat.sub_le_sub_right (hmax t ht) _
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [Nat.succ_mul]
    omega
  · intro x hx y hy he
    have hh := eq x hx
    change (x-a)/(d*p) = (y-a)/(d*p) at he
    rw [he,eq y hy] at hh
    have := hmin x hx
    have := hmin y hy
    omega

#print axioms spacing
end Erdos272.Nonstarred.Cutoff820.AllOrders

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical
variable {A P : Finset ℕ} {z d g D p x y : ℕ}

structure Scale (P : Finset ℕ) (z g D : ℕ) : Prop where
  pos : 0 < g
  factor : 0 < D
  line : Line P (g*D)
  res : ∀ x ∈ P, z ≡ x [MOD g]
  maximal : ∀ p, Nat.Prime p → p ∣ D → ∀ x ∈ P, ¬ z ≡ x [MOD g*p]

theorem choose_scale (hp : NonemptyAP P) (z : ℕ) : ∃ g D, Scale P z g D := by
  obtain ⟨d,hd,hl⟩ := line_of_ap hp
  let S := d.divisors.filter (fun g => ∀ x ∈ P, z ≡ x [MOD g])
  have hn : S.Nonempty :=
    ⟨1,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,hd.ne'⟩,fun _ _ => Nat.modEq_one⟩⟩
  let g := S.max' hn
  have hmem : g ∈ S := max'_mem _ _
  obtain ⟨hdiv,hr⟩ := mem_filter.mp hmem
  have hg := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hdiv).1 hd
  obtain ⟨D,hD⟩ := (Nat.mem_divisors.mp hdiv).1
  have hpos : 0 < D := Nat.pos_of_dvd_of_pos (show D ∣ d by rw [hD]; exact dvd_mul_left _ _) hd
  refine ⟨g,D,hg,hpos,hD ▸ hl,hr,?_⟩
  intro p hp' hpd x hx he
  have hgd : g*p ∣ d := hD.symm ▸ Nat.mul_dvd_mul_left g hpd
  have hgp : g*p ∈ S := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hgd,hd.ne'⟩,
    fun y hy => he.trans ((hl x hx y hy).residue.of_dvd hgd)⟩
  exact (not_lt_of_ge (show g*p ≤ g from le_max' S _ hgp))
    (by simpa using Nat.mul_lt_mul_of_pos_left hp'.one_lt hg)

theorem combine_residue (h : x ≡ y [MOD d]) (k : x ≡ y [MOD g]) :
    x ≡ y [MOD d.lcm g] := by
  rcases le_total x y with he|he
  · exact (Nat.modEq_iff_dvd' he).mpr (Nat.lcm_dvd ((Nat.modEq_iff_dvd' he).mp h)
      ((Nat.modEq_iff_dvd' he).mp k))
  · exact ((Nat.modEq_iff_dvd' he).mpr (Nat.lcm_dvd ((Nat.modEq_iff_dvd' he).mp h.symm)
      ((Nat.modEq_iff_dvd' he).mp k.symm))).symm

private theorem scale_spacing (hg : 0 < g) (hp : Nat.Prime p) (hn : ¬ p ∣ D)
    (h : x ≡ y [MOD g*D]) (k : x ≡ y [MOD g*p]) : x ≡ y [MOD g*D*p] := by
  have aux (t : ℕ) (ht : g*D ∣ t) (hs : g*p ∣ t) : g*D*p ∣ t := by
    obtain ⟨r,rfl⟩ := ht
    rw [mul_assoc] at hs
    have := (hp.dvd_mul.mp ((Nat.mul_dvd_mul_iff_left hg).mp hs)).resolve_left hn
    exact Nat.mul_dvd_mul_left _ this
  rcases le_total x y with he|he
  · exact (Nat.modEq_iff_dvd' he).mpr (aux _ ((Nat.modEq_iff_dvd' he).mp h)
      ((Nat.modEq_iff_dvd' he).mp k))
  · exact ((Nat.modEq_iff_dvd' he).mpr (aux _ ((Nat.modEq_iff_dvd' he).mp h.symm)
      ((Nat.modEq_iff_dvd' he).mp k.symm))).symm

noncomputable def sieveClass (A P : Finset ℕ) (z g D p : ℕ) :=
  if p ∣ D then P ∩ component A z g else P.filter (fun x => z ≡ x [MOD g*p])

theorem class_bound (hs : Scale P z g D) (hz : z ∈ A) (hl : longest A ≤ P.card)
    (hp : Nat.Prime p) :
    (sieveClass A P z g D p).card ≤ (P.card+p-1)/p := by
  unfold sieveClass
  split
  · next h =>
      have hh := spacing (component_line A z g) hs.pos hp.pos
        (show P ∩ component A z g ⊆ component A z g from inter_subset_right)
        (fun x hx y hy => (hs.line x (mem_inter.mp hx).1 y (mem_inter.mp hy).1).residue.of_dvd
          (Nat.mul_dvd_mul_left g h))
      exact hh.trans (Nat.div_le_div_right (Nat.sub_le_sub_right
        (Nat.add_le_add_right ((component_cap hz hs.pos).trans hl) _) _))
  · next h =>
      refine spacing hs.line (Nat.mul_pos hs.pos hs.factor) hp.pos (filter_subset _ _) ?_
      intro x hx y hy
      obtain ⟨a,b⟩ := mem_filter.mp hx
      obtain ⟨c,d⟩ := mem_filter.mp hy
      exact scale_spacing hs.pos hp h (hs.line x a y c).residue (b.symm.trans d)

#print axioms class_bound
end Erdos272.Nonstarred.Cutoff820.AllOrders
