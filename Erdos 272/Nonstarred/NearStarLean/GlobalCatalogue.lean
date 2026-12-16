import Nonstarred.NearStarLean.LineWindows
import Nonstarred.NearStarLean.RootedWitness
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval

namespace Erdos272.Nonstarred

open Finset
open scoped BigOperators

def apSteps (n : ℕ) : Finset ℕ := Icc 1 n

def apCells (n c : ℕ) (F : Finset (Finset ℕ)) (d : ℕ) : Finset (ℕ × ℕ) :=
  (range n ×ˢ range n).filter fun p =>
    3 ≤ p.1+p.2 ∧ p.1*d ≤ c ∧ scaledRootedInterval c d p ∈ F

noncomputable def cellSlots (p : ℕ × ℕ) : Finset (ℤ × ℤ) := by
  classical
  exact
  (Icc (-(p.1 : ℤ)) (p.2 : ℤ) ×ˢ Icc (-(p.1 : ℤ)) (p.2 : ℤ)).filter
    PrimitiveBadSlot

noncomputable def apSlots (n c : ℕ) (F : Finset (Finset ℕ)) (d : ℕ) : Finset (ℤ × ℤ) :=
  (apCells n c F d).biUnion cellSlots

theorem apSlots_cover (n c : ℕ) (F : Finset (Finset ℕ)) (d : ℕ) :
    lineCovers (apCells n c F d) (apSlots n c F d) := by
  classical
  intro p hp w hw hlo hhi
  exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hlo,hw.1.le.trans hhi⟩,
      mem_Icc.mpr ⟨hlo.trans hw.1.le,hhi⟩⟩,hw⟩⟩

theorem apCells_cover_members {n c : ℕ} {F : Finset (Finset ℕ)} (hF : Admissible n F)
    {A : Finset ℕ} (hA : A ∈ rootedLarge F c) (hap : NonemptyAP A) :
    ∃ d ∈ apSteps n, ∃ p ∈ apCells n c F d, A = scaledRootedInterval c d p := by
  obtain ⟨hR,hl⟩ := mem_filter.mp hA
  obtain ⟨hm,hc⟩ := mem_filter.mp hR
  obtain ⟨d,hd,p,hsize,hpc,he⟩ := scaledRootedInterval_of_AP hap hc hl
  have hm' {j : ℕ} (hj : j ≤ p.1+p.2) : c-p.1*d+j*d ∈ A :=
    he.symm ▸ mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩
  have hleft := (hF.1.1.1 A hm _ (hm' (j := 0) (by omega))).1
  have hright := (hF.1.1.1 A hm _ (hm' (j := p.1+p.2) le_rfl)).2
  have hstep := (hF.1.1.1 A hm _ (hm' (j := 1) (by omega))).2
  have hcn := (hF.1.1.1 A hm c hc).2
  have hcp := (hF.1.1.1 A hm c hc).1
  rw [Nat.add_mul] at hright
  have hmul (x : ℕ) : x ≤ x*d := by simpa using Nat.mul_le_mul_left x (show 1 ≤ d by omega)
  have h₁ := hmul p.1
  have h₂ := hmul p.2
  refine ⟨d,mem_Icc.mpr ⟨hd,by omega⟩,p,?_ ,he⟩
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,
    hsize,hpc,he ▸ hm⟩

noncomputable def rootedAPs (F : Finset (Finset ℕ)) (c : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (rootedLarge F c).filter NonemptyAP

theorem global_ap_demand {n c : ℕ} {F : Finset (Finset ℕ)} (hF : Admissible n F) :
    (rootedAPs F c).card ≤ ∑ d ∈ apSteps n, (apCells n c F d).card := by
  classical
  let T := (apSteps n).sigma (apCells n c F)
  have hsub : rootedAPs F c ⊆
      T.image (fun p => scaledRootedInterval c p.1 p.2) := by
    intro A hA
    change A ∈ (rootedLarge F c).filter NonemptyAP at hA
    obtain ⟨d,hd,p,hp,he⟩ := apCells_cover_members hF (mem_filter.mp hA).1 (mem_filter.mp hA).2
    exact mem_image.mpr ⟨⟨d,p⟩,mem_sigma.mpr ⟨hd,hp⟩,he.symm⟩
  exact (card_le_card hsub).trans (card_image_le.trans_eq (card_sigma _ _))

def affinePoint (c d : ℕ) (x : ℤ) : ℕ := ((c : ℤ)+(d : ℤ)*x).toNat

def affinePair (c d : ℕ) (w : ℤ × ℤ) : Finset ℕ :=
  {affinePoint c d w.1,affinePoint c d w.2}

theorem affinePoint_mem {c d : ℕ} {p : ℕ × ℕ} (hp : p.1*d ≤ c)
    {x : ℤ} (hlo : -(p.1 : ℤ) ≤ x) (hhi : x ≤ (p.2 : ℤ)) :
    affinePoint c d x ∈ scaledRootedInterval c d p ∧
    (affinePoint c d x : ℤ) = (c : ℤ)+(d : ℤ)*x := by
  let y : ℤ := (p.1 : ℤ)+x
  let j := y.toNat
  have hy : 0 ≤ y := by dsimp [y]; omega
  have hj : (j : ℤ) = y := Int.toNat_of_nonneg hy
  have hj' : j < p.1+p.2+1 := by dsimp [y] at hj; omega
  have ha : ((c-p.1*d+j*d : ℕ) : ℤ) = (c : ℤ)+(d : ℤ)*x := by
    rw [Nat.cast_add,Nat.cast_sub hp,Nat.cast_mul,Nat.cast_mul,hj]
    dsimp [y]
    ring
  have hpoint : affinePoint c d x = c-p.1*d+j*d := by
    unfold affinePoint
    rw [← ha]
    exact Int.toNat_natCast _
  exact ⟨mem_image.mpr ⟨j,mem_range.mpr hj',hpoint.symm⟩,hpoint.symm ▸ ha⟩

private theorem ap_three_midpoint {x y z : ℕ} (hxy : x < y) (hyz : y < z)
    (hAP : NonemptyAP ({x,y,z} : Finset ℕ)) : x+z = 2*y := by
  obtain ⟨a,d,k,hd,hk,h⟩ := hAP
  have he : (range k).image (fun i => a+i*d) = ({x,y,z} : Finset ℕ) := by
    ext t
    simp only [h,mem_image,mem_range]
    exact exists_congr fun _ => and_congr_right fun _ => eq_comm
  have hi : Function.Injective (fun i : ℕ => a+i*d) := fun i j e =>
    (Nat.mul_left_inj hd.ne').mp (Nat.add_left_cancel e)
  have h3 : ({x,y,z} : Finset ℕ).card = 3 := by
    rw [card_insert_of_not_mem (by simp [hxy.ne,(hxy.trans hyz).ne]),card_pair hyz.ne]
  rw [← he,card_image_of_injective _ hi,card_range] at h3
  subst k
  obtain ⟨i,hi',hx⟩ := (h x).mp (by simp)
  obtain ⟨j,hj,hy⟩ := (h y).mp (by simp)
  obtain ⟨l,hl,hz⟩ := (h z).mp (by simp)
  have hij : i < j := by
    by_contra! hh
    have hm := Nat.mul_le_mul_right d hh
    omega
  have hjl : j < l := by
    by_contra! hh
    have hm := Nat.mul_le_mul_right d hh
    omega
  have ei : i = 0 := by omega
  have ej : j = 1 := by omega
  have el : l = 2 := by omega
  subst i j l
  omega

private theorem bad_affine_triple {c d : ℕ} {w : ℤ × ℤ}
    (hd : 0 < d) (hw : PrimitiveBadSlot w)
    (hx : (affinePoint c d w.1 : ℤ) = (c : ℤ)+(d : ℤ)*w.1)
    (hy : (affinePoint c d w.2 : ℤ) = (c : ℤ)+(d : ℤ)*w.2) :
    ¬ NonemptyAP (insert c (affinePair c d w)) := by
  intro hap
  obtain ⟨hord,h₁,h₂,_,ha,hb,hc⟩ := hw
  let x := affinePoint c d w.1
  let y := affinePoint c d w.2
  have hxyInt : (x : ℤ) < (y : ℤ) := by
    change (affinePoint c d w.1 : ℤ) < (affinePoint c d w.2 : ℤ)
    rw [hx,hy]
    exact add_lt_add_left (mul_lt_mul_of_pos_left hord (by exact_mod_cast hd)) _
  have hxy : x < y := by exact_mod_cast hxyInt
  have hxc : x ≠ c := by
    intro he
    change (x : ℤ) = _ at hx
    rw [he] at hx
    have hdz : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
    exact h₁ ((mul_eq_zero.mp (show (d : ℤ)*w.1 = 0 by omega)).resolve_left hdz)
  have hyc : y ≠ c := by
    intro he
    change (y : ℤ) = _ at hy
    rw [he] at hy
    have hdz : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
    exact h₂ ((mul_eq_zero.mp (show (d : ℤ)*w.2 = 0 by omega)).resolve_left hdz)
  change NonemptyAP ({c,x,y} : Finset ℕ) at hap
  have cancel {a b : ℤ} (h : (d : ℤ)*a = (d : ℤ)*b) : a = b :=
    mul_left_cancel₀ (by exact_mod_cast hd.ne') h
  rcases lt_or_gt_of_ne hxc with hxc | hcx
  · rcases lt_or_gt_of_ne hyc with hyc | hcy
    · have hap' : NonemptyAP ({x,y,c} : Finset ℕ) := by
        convert hap using 1 <;> ext z <;> simp only [mem_insert,mem_singleton] <;> tauto
      have hm := ap_three_midpoint hxy hyc hap'
      have hm' : (x : ℤ)+(c : ℤ) = 2*(y : ℤ) := by exact_mod_cast hm
      change (x : ℤ) = _ at hx
      change (y : ℤ) = _ at hy
      rw [hx,hy] at hm'
      apply hc
      apply cancel
      calc
        (d : ℤ)*w.1 = 2*((d : ℤ)*w.2) := by omega
        _ = (d : ℤ)*(2*w.2) := by ring
    · have hap' : NonemptyAP ({x,c,y} : Finset ℕ) := by simpa only [insert_comm] using hap
      have hm := ap_three_midpoint hxc hcy hap'
      have hm' : (x : ℤ)+(y : ℤ) = 2*(c : ℤ) := by exact_mod_cast hm
      change (x : ℤ) = _ at hx
      change (y : ℤ) = _ at hy
      rw [hx,hy] at hm'
      apply hb
      apply cancel
      calc
        (d : ℤ)*w.1 = -((d : ℤ)*w.2) := by omega
        _ = (d : ℤ)*(-w.2) := by ring
  · have hm := ap_three_midpoint hcx hxy hap
    have hm' : (c : ℤ)+(y : ℤ) = 2*(x : ℤ) := by exact_mod_cast hm
    change (x : ℤ) = _ at hx
    change (y : ℤ) = _ at hy
    rw [hx,hy] at hm'
    apply ha
    apply cancel
    calc
      (d : ℤ)*(2*w.1) = 2*((d : ℤ)*w.1) := by ring
      _ = (d : ℤ)*w.2 := by omega


theorem apSlot_realized {n c d : ℕ} {F : Finset (Finset ℕ)}
    (hd : 0 < d) {w : ℤ × ℤ} (hw : w ∈ apSlots n c F d) :
    PrimitiveBadSlot w ∧
      (affinePoint c d w.1 : ℤ) = (c : ℤ)+(d : ℤ)*w.1 ∧
      (affinePoint c d w.2 : ℤ) = (c : ℤ)+(d : ℤ)*w.2 ∧
      ∃ A ∈ rootedLarge F c, NonemptyAP A ∧ insert c (affinePair c d w) ⊆ A := by
  classical
  obtain ⟨p,hp,hw⟩ := mem_biUnion.mp hw
  obtain ⟨_,hsize,hpc,hF'⟩ := mem_filter.mp hp
  obtain ⟨hbox,hbad⟩ := mem_filter.mp hw
  obtain ⟨hx,hy⟩ := mem_product.mp hbox
  obtain ⟨hxA,hxZ⟩ := affinePoint_mem (d := d) hpc (mem_Icc.mp hx).1 (mem_Icc.mp hx).2
  obtain ⟨hyA,hyZ⟩ := affinePoint_mem (d := d) hpc (mem_Icc.mp hy).1 (mem_Icc.mp hy).2
  let A := scaledRootedInterval c d p
  have hcA : c ∈ A := mem_image.mpr ⟨p.1,mem_range.mpr (by omega),by omega⟩
  have hai : Function.Injective (fun i : ℕ => c-p.1*d+i*d) := fun i j he =>
    (Nat.mul_left_inj hd.ne').mp (Nat.add_left_cancel he)
  have hcard : A.card = p.1+p.2+1 := by
    dsimp [A,scaledRootedInterval]
    rw [card_image_of_injective _ hai,card_range]
  have hap : NonemptyAP A := by
    refine ⟨c-p.1*d,d,p.1+p.2+1,hd,by omega,fun x => ?_⟩
    simp only [A,scaledRootedInterval,mem_image,mem_range]
    exact exists_congr fun _ => and_congr_right fun _ => eq_comm
  refine ⟨hbad,hxZ,hyZ,A,mem_filter.mpr ⟨mem_filter.mpr ⟨hF',hcA⟩,by omega⟩,hap,?_⟩
  intro x hx
  simp only [affinePair,mem_insert,mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

private theorem affine_gcd {c d : ℕ} {w : ℤ × ℤ} (hw : PrimitiveBadSlot w)
    (hx : (affinePoint c d w.1 : ℤ) = (c : ℤ)+(d : ℤ)*w.1)
    (hy : (affinePoint c d w.2 : ℤ) = (c : ℤ)+(d : ℤ)*w.2) :
    Int.gcd ((affinePoint c d w.1 : ℤ)-c) ((affinePoint c d w.2 : ℤ)-c) = d := by
  rw [hx,hy,add_sub_cancel_left,add_sub_cancel_left,Int.gcd_mul_left,Int.natAbs_natCast]
  change d * (w.1.natAbs.gcd w.2.natAbs) = d
  rw [show w.1.natAbs.gcd w.2.natAbs = 1 from hw.2.2.2.1, Nat.mul_one]

noncomputable def globalAPCharges (n c : ℕ) (F : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  ((apSteps n).sigma (apSlots n c F)).image fun p => affinePair c p.1 p.2

theorem globalAPCharges_injOn {n c : ℕ} {F : Finset (Finset ℕ)} (hF : Admissible n F) :
    Set.InjOn (fun p : Sigma (fun _ : ℕ => ℤ × ℤ) => affinePair c p.1 p.2)
      (↑((apSteps n).sigma (apSlots n c F)) : Set (Sigma (fun _ : ℕ => ℤ × ℤ))) := by
  rintro ⟨d,w⟩ hd' ⟨e,v⟩ he' he
  obtain ⟨hdS,hw⟩ := mem_sigma.mp hd'
  obtain ⟨heS,hv⟩ := mem_sigma.mp he'
  have hd : 0 < d := (mem_Icc.mp hdS).1
  have hde : 0 < e := (mem_Icc.mp heS).1
  obtain ⟨hw',hwx,hwy,_⟩ := apSlot_realized hd hw
  obtain ⟨hv',hvx,hvy,_⟩ := apSlot_realized hde hv
  let x := affinePoint c d w.1
  let y := affinePoint c d w.2
  let u := affinePoint c e v.1
  let t := affinePoint c e v.2
  have hdZ : 0 < (d : ℤ) := by exact_mod_cast hd
  have heZ : 0 < (e : ℤ) := by exact_mod_cast hde
  have hxy : x < y := by
    exact_mod_cast (show (x : ℤ) < (y : ℤ) by
      change (affinePoint c d w.1 : ℤ) < (affinePoint c d w.2 : ℤ)
      rw [hwx,hwy]; exact add_lt_add_left (mul_lt_mul_of_pos_left hw'.1 hdZ) _)
  have hut : u < t := by
    exact_mod_cast (show (u : ℤ) < (t : ℤ) by
      change (affinePoint c e v.1 : ℤ) < (affinePoint c e v.2 : ℤ)
      rw [hvx,hvy]; exact add_lt_add_left (mul_lt_mul_of_pos_left hv'.1 heZ) _)
  change ({x,y} : Finset ℕ) = {u,t} at he
  have hx : x ∈ ({u,t} : Finset ℕ) := he ▸ mem_insert_self _ _
  have hy : y ∈ ({u,t} : Finset ℕ) := he ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert,mem_singleton] at hx hy
  have hxu : x = u := by omega
  have hyt : y = t := by omega
  have hg := affine_gcd hw' hwx hwy
  have hg' := affine_gcd hv' hvx hvy
  change Int.gcd ((x : ℤ)-c) ((y : ℤ)-c) = d at hg
  change Int.gcd ((u : ℤ)-c) ((t : ℤ)-c) = e at hg'
  rw [hxu,hyt] at hg
  have hde' := hg.symm.trans hg'
  have hxEq := congrArg (fun x : ℕ => (x : ℤ)) hxu
  have hyEq := congrArg (fun x : ℕ => (x : ℤ)) hyt
  change (x : ℤ) = (u : ℤ) at hxEq
  change (y : ℤ) = (t : ℤ) at hyEq
  change (x : ℤ) = _ at hwx
  change (y : ℤ) = _ at hwy
  change (u : ℤ) = _ at hvx
  change (t : ℤ) = _ at hvy
  have h₁ := hwx.symm.trans (hxEq.trans hvx)
  have h₂ := hwy.symm.trans (hyEq.trans hvy)
  change (c : ℤ)+(d : ℤ)*w.1 = (c : ℤ)+(e : ℤ)*v.1 at h₁
  change (c : ℤ)+(d : ℤ)*w.2 = (c : ℤ)+(e : ℤ)*v.2 at h₂
  rw [← hde'] at h₁ h₂
  have hwv : w = v := Prod.ext
    ((mul_left_cancel₀ (ne_of_gt hdZ)) (by omega))
    ((mul_left_cancel₀ (ne_of_gt hdZ)) (by omega))
  exact Sigma.ext hde' (heq_of_eq hwv)

theorem globalAPCharges_card {n c : ℕ} {F : Finset (Finset ℕ)} (hF : Admissible n F) :
    (globalAPCharges n c F).card = ∑ d ∈ apSteps n, (apSlots n c F d).card := by
  rw [globalAPCharges,← card_sigma]
  exact card_image_of_injOn (globalAPCharges_injOn hF)

theorem globalAPCharge_spec {n c : ℕ} {F : Finset (Finset ℕ)} (hF : Admissible n F)
    {S : Finset ℕ} (hS : S ∈ globalAPCharges n c F) :
    S ∈ (noncentralGround n c).powersetCard 2 ∧
    ¬ NonemptyAP (insert c S) ∧ insert c S ∉ F ∧
    ∃ A ∈ rootedLarge F c, NonemptyAP A ∧ insert c S ⊆ A := by
  obtain ⟨⟨d,w⟩,hm,rfl⟩ := mem_image.mp hS
  obtain ⟨hd,hw⟩ := mem_sigma.mp hm
  have hpos : 0 < d := (mem_Icc.mp hd).1
  obtain ⟨hbad,hx,hy,A,hA,hap,hsub⟩ := apSlot_realized hpos hw
  let x := affinePoint c d w.1
  let y := affinePoint c d w.2
  have hdZ : 0 < (d : ℤ) := by exact_mod_cast hpos
  have hxy : x < y := by
    exact_mod_cast (show (x : ℤ) < (y : ℤ) by
      change (affinePoint c d w.1 : ℤ) < (affinePoint c d w.2 : ℤ)
      rw [hx,hy]; exact add_lt_add_left (mul_lt_mul_of_pos_left hbad.1 hdZ) _)
  have nc {u : ℕ} {w : ℤ} (h : (u : ℤ) = (c : ℤ)+(d : ℤ)*w) (hn : w ≠ 0) :
      u ≠ c := by
    intro he
    rw [he] at h
    exact hn ((mul_eq_zero.mp (show (d : ℤ)*w = 0 by omega)).resolve_left (ne_of_gt hdZ))
  have hncx := nc hx hbad.2.1
  have hncy := nc hy hbad.2.2.1
  have hnAP := bad_affine_triple hpos hbad hx hy
  have hAF := (mem_filter.mp (mem_filter.mp hA).1).1
  refine ⟨mem_powersetCard.mpr ⟨?_,card_pair hxy.ne⟩, hnAP, ?_, A,hA,hap,hsub⟩
  · intro z hz
    have hzA := hsub (mem_insert_of_mem hz)
    have hneq : z ≠ c := by
      rcases mem_insert.mp hz with h | h
      · exact h.trans_ne hncx
      · exact (mem_singleton.mp h).trans_ne hncy
    exact mem_erase.mpr ⟨hneq,mem_Icc.mpr (hF.1.1.1 A hAF z hzA)⟩
  · intro hT
    have hne : insert c (affinePair c d w) ≠ A := fun he => hnAP (he.symm ▸ hap)
    have he := inter_eq_left.mpr hsub
    exact hnAP (he ▸ hF.1.1.2 _ hT A hAF hne)

theorem few_avoider_bound {n c : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hfew : (F.filter fun B => c ∉ B).card ≤ 3) : F.card ≤ n.choose 2+1 := by
  classical
  let Z := (rootedLarge F c).filter fun A => ¬ NonemptyAP A
  obtain ⟨Q,hQ,hcard,hforbid,howns⟩ := nonAP_rooted_charges hF
    (filter_subset _ _ : Z ⊆ rootedLarge F c) (fun _ h => (mem_filter.mp h).2)
  let P := globalAPCharges n c F
  have hdis : Disjoint Q P := by
    rw [disjoint_left]
    intro S hSQ hSP
    obtain ⟨A,hA,hown⟩ := howns S hSQ
    obtain ⟨_,_,_,B,hB,hAP,hsub⟩ := globalAPCharge_spec hF hSP
    have he := hown B (mem_filter.mp (mem_filter.mp hB).1).1 hsub
    exact (mem_filter.mp hA).2 (he ▸ hAP)
  have hD := global_ap_demand (c := c) hF
  have hs := filter_card_add_filter_neg_card_eq_card
    (s := rootedLarge F c) NonemptyAP
  change (rootedAPs F c).card + Z.card = (rootedLarge F c).card at hs
  change Q.card = Z.card at hcard
  refine few_avoider_bound_from_line_catalogues (K := apSteps n) (apCells n c F) (apSlots n c F) Q.card
    hF hc (fun _ hd => (mem_Icc.mp hd).1) hfew
    (fun _ _ _ hp => (mem_filter.mp hp).2.1)
    (fun _ _ _ hp => (mem_filter.mp hp).2.2)
    (fun d _ => apSlots_cover n c F d) (Q := Q ∪ P) ?_ ?_ (by omega) ?_
  · exact union_subset hQ (fun _ hS => (globalAPCharge_spec hF hS).1)
  · intro S hS
    exact (mem_union.mp hS).elim (hforbid S) (fun h => (globalAPCharge_spec hF h).2.2.1)
  · rw [card_union_of_disjoint hdis,globalAPCharges_card hF]

#print axioms global_ap_demand
#print axioms globalAPCharges_card
#print axioms globalAPCharge_spec
#print axioms few_avoider_bound

end Erdos272.Nonstarred
