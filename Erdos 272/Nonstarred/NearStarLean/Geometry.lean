import Nonstarred.Basic
import Nonstarred.SharperNearStar
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max

namespace Erdos272.Nonstarred

open Finset

def LargeAvoider (n c h : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Icc 1 n ∧ c ∉ A ∧ n ≤ A.card + h

private theorem inter_lower {n c h k : ℕ} {A B : Finset ℕ}
    (hc : c ∈ Icc 1 n) (ha : A ⊆ Icc 1 n) (hb : B ⊆ Icc 1 n)
    (hca : c ∉ A) (hcb : c ∉ B) (haa : n ≤ A.card + h) (hbb : n ≤ B.card + k) :
    n + 1 ≤ (A ∩ B).card + h + k := by
  have hu : A ∪ B ⊆ (Icc 1 n).erase c := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact mem_erase.mpr ⟨fun e => hca (e ▸ hx), ha hx⟩
    · exact mem_erase.mpr ⟨fun e => hcb (e ▸ hx), hb hx⟩
  have hh := card_le_card hu
  rw [card_erase_of_mem hc, Nat.card_Icc] at hh
  have hi := card_inter_add_card_union A B
  have hn := (mem_Icc.mp hc).2
  have hp := (mem_Icc.mp hc).1
  omega

theorem largeAvoider_triple_card {n c h : ℕ} {A B D : Finset ℕ}
    (hc : c ∈ Icc 1 n) (ha : LargeAvoider n c h A)
    (hb : LargeAvoider n c h B) (hd : LargeAvoider n c h D) :
    n + 2 ≤ (A ∩ B ∩ D).card + 3*h := by
  have hAB := inter_lower hc ha.1 hb.1 ha.2.1 hb.2.1 ha.2.2 hb.2.2
  have hABC := inter_lower (h := 2*h-1) hc
    (show A ∩ B ⊆ Icc 1 n from fun _ hx => ha.1 (mem_inter.mp hx).1) hd.1
    (fun hx => ha.2.1 (mem_inter.mp hx).1) hd.2.1 (by
      have hle := card_le_card ha.1
      rw [Nat.card_Icc] at hle
      have hp := (mem_Icc.mp hc).1
      have hn := (mem_Icc.mp hc).2
      omega) hd.2.2
  have hle := card_le_card ha.1
  have hi : (A ∩ B).card ≤ A.card := card_le_card inter_subset_left
  rw [Nat.card_Icc] at hle
  omega

private theorem ap_card {A : Finset ℕ} {a d k : ℕ} (hd : 0 < d)
    (ha : ∀ x, x ∈ A ↔ ∃ i < k, x = a + i*d) : A.card = k := by
  have he : (range k).image (fun i => a + i*d) = A := by
    ext x
    simp only [mem_image, mem_range, ha]
    exact exists_congr fun _ => and_congr_right fun _ => eq_comm
  rw [← he, card_image_of_injective, card_range]
  intro i j hij
  exact (Nat.mul_left_inj hd.ne').mp (Nat.add_left_cancel hij)

private theorem step_mul_le {A : Finset ℕ} {n a d k : ℕ} (hk : 0 < k)
    (hA : A ⊆ Icc 1 n) (ha : ∀ x, x ∈ A ↔ ∃ i < k, x = a + i*d) :
    (k-1)*d + 1 ≤ n := by
  have hfirst := mem_Icc.mp (hA ((ha a).2 ⟨0, hk, by simp⟩))
  have hlast := mem_Icc.mp (hA ((ha (a+(k-1)*d)).2 ⟨k-1, by omega, rfl⟩))
  omega

theorem largeAvoider_step_le_two {n c h : ℕ} {A B : Finset ℕ}
    (hc : c ∈ Icc 1 n) (hh : 2 ≤ h) (hn : 10*h ≤ 3*n+2)
    (ha : LargeAvoider n c h A) (hb : LargeAvoider n c h B)
    {a d k : ℕ} (hd : 0 < d) (hk : 0 < k)
    (hap : ∀ x, x ∈ A ∩ B ↔ ∃ i < k, x = a + i*d) : d ≤ 2 := by
  have hi := inter_lower hc ha.1 hb.1 ha.2.1 hb.2.1 ha.2.2 hb.2.2
  rw [ap_card hd hap] at hi
  have hlen := step_mul_le hk (show A ∩ B ⊆ Icc 1 n from
    fun _ hx => ha.1 (mem_inter.mp hx).1) hap
  have ht := (near_star_threshold_arithmetic hh hn).2.1
  by_contra! h
  have := Nat.mul_le_mul_left (k-1) h
  omega

private theorem parity_card_le {S : Finset ℕ} {a k p : ℕ}
    (hs : S ⊆ Icc a (a+k-1)) (hk : 0 < k)
    (hp : ∀ x ∈ S, x % 2 = p) : S.card ≤ (k+1)/2 := by
  refine card_le_card_of_injOn (fun x => (x-a)/2) (t := range ((k+1)/2)) ?_ ?_ |>.trans_eq (card_range _)
  · intro x hx
    have := mem_Icc.mp (hs hx)
    rw [mem_range]
    change (x-a)/2 < (k+1)/2
    omega
  · intro x hx y hy he
    have hx' := (mem_Icc.mp (hs hx)).1
    have hy' := (mem_Icc.mp (hs hy)).1
    have hxp := hp x hx
    have hyp := hp y hy
    change (x-a)/2 = (y-a)/2 at he
    omega

private theorem ap_step_one {S : Finset ℕ} {a k : ℕ} (hk : 0 < k)
    (ha : ∀ x, x ∈ S ↔ ∃ i < k, x = a + i*1) : S = Icc a (a+k-1) := by
  ext x
  rw [ha, mem_Icc]
  constructor
  · rintro ⟨i, hi, he⟩
    omega
  · intro hx
    exact ⟨x-a, by omega, by omega⟩

private theorem ap_step_two_parity {S : Finset ℕ} {a k : ℕ}
    (ha : ∀ x, x ∈ S ↔ ∃ i < k, x = a + i*2) {x : ℕ} (hx : x ∈ S) :
    x % 2 = a % 2 := by
  obtain ⟨i, hi, he⟩ := (ha x).1 hx
  omega


private theorem union_card_bound {n c : ℕ} {S T : Finset ℕ}
    (hc : c ∈ Icc 1 n) (hs : S ⊆ Icc 1 n) (ht : T ⊆ Icc 1 n)
    (hcs : c ∉ S) (hct : c ∉ T) (hst : Disjoint S T) :
    S.card + T.card + 1 ≤ n := by
  have hsub : S ∪ T ⊆ (Icc 1 n).erase c := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact mem_erase.mpr ⟨fun he => hcs (he ▸ hx), hs hx⟩
    · exact mem_erase.mpr ⟨fun he => hct (he ▸ hx), ht hx⟩
  have h := card_le_card hsub
  rw [card_union_of_disjoint hst, card_erase_of_mem hc, Nat.card_Icc] at h
  obtain ⟨hl, hu⟩ := mem_Icc.mp hc
  omega

private theorem parity_filter_bound {S : Finset ℕ} {a k p : ℕ}
    (hS : S ⊆ Icc a (a+k-1)) (hk : 0 < k) :
    (S.filter fun x => x % 2 = p).card ≤ (k+1)/2 :=
  parity_card_le (fun _ hx => hS (mem_filter.mp hx).1) hk
    (fun _ hx => (mem_filter.mp hx).2)

private theorem step_two_neighbors_impossible {n c h : ℕ} {A B D : Finset ℕ}
    (hc : c ∈ Icc 1 n) (hh : 2 ≤ h) (hn : 10*h ≤ 3*n+2)
    (ha : LargeAvoider n c h A) (hb : LargeAvoider n c h B)
    (hd : LargeAvoider n c h D) (hBD : NonemptyAP (B ∩ D))
    {a b k l : ℕ}
    (hab : ∀ x, x ∈ A ∩ B ↔ ∃ i < k, x = a + i*2)
    (had : ∀ x, x ∈ A ∩ D ↔ ∃ i < l, x = b + i*2) : False := by
  obtain ⟨h3, _, h5, hstrict⟩ := near_star_threshold_arithmetic hh hn
  have htr := largeAvoider_triple_card hc ha hb hd
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (A ∩ B ∩ D).card by omega)
  have hza := (mem_inter.mp (mem_inter.mp hz).1).1
  have hp : a % 2 = b % 2 :=
    (ap_step_two_parity hab (mem_inter.mp hz).1).symm.trans
      (ap_step_two_parity had (mem_inter.mpr ⟨hza, (mem_inter.mp hz).2⟩))
  let p := a % 2
  let S := A.filter fun x => x % 2 ≠ p
  have hAp : (A.filter fun x => x % 2 = p).card ≤ (n+1)/2 :=
    parity_filter_bound (a := 1) (by simpa using ha.1) (by have := (mem_Icc.mp hc).1; have := (mem_Icc.mp hc).2; omega)
  have hAS : (A.filter fun x => x % 2 = p).card + S.card = A.card :=
    filter_card_add_filter_neg_card_eq_card (fun x => x % 2 = p)
  have hdis : Disjoint S (B ∪ D) := by
    rw [disjoint_left]
    intro x hx hu
    have ⟨hxA, hxP⟩ := mem_filter.mp hx
    rcases mem_union.mp hu with hxB | hxD
    · exact hxP (ap_step_two_parity hab (mem_inter.mpr ⟨hxA, hxB⟩))
    · exact hxP ((ap_step_two_parity had (mem_inter.mpr ⟨hxA, hxD⟩)).trans hp.symm)
  have hU := union_card_bound hc (S := S) (T := B ∪ D)
    (fun _ hx => ha.1 (mem_filter.mp hx).1)
    (union_subset hb.1 hd.1) (fun hx => ha.2.1 (mem_filter.mp hx).1)
    (fun hx => (mem_union.mp hx).elim hb.2.1 hd.2.1) hdis
  have hcard := card_inter_add_card_union B D
  have hb' := hb.2.2
  have hd' := hd.2.2
  have ha' := ha.2.2
  obtain ⟨u, d, m, hstep, hm, hUap⟩ := hBD
  rw [ap_card hstep hUap] at hcard
  have hsize : 2*h ≤ m := by omega
  have hlarge : (n+1)/2 < m := by omega
  have hg := step_mul_le hm (show B ∩ D ⊆ Icc 1 n from
    fun _ hx => hb.1 (mem_inter.mp hx).1) hUap
  have h1 : d = 1 := by
    by_contra hne
    have := Nat.mul_le_mul_left (m-1) (show 2 ≤ d by omega)
    omega
  subst d
  let T := (B ∩ D).filter fun x => x % 2 ≠ p
  have hDp : ((B ∩ D).filter fun x => x % 2 = p).card ≤ (m+1)/2 :=
    parity_filter_bound (a := u) (by rw [ap_step_one hm hUap]) hm
  have hDT : ((B ∩ D).filter fun x => x % 2 = p).card + T.card = m :=
    (filter_card_add_filter_neg_card_eq_card (fun x => x % 2 = p)).trans (ap_card (by decide) hUap)
  have hdis' : Disjoint T A := by
    rw [disjoint_left]
    intro x hx hxA
    have ⟨hxBD, hxP⟩ := mem_filter.mp hx
    exact hxP (ap_step_two_parity hab (mem_inter.mpr ⟨hxA, (mem_inter.mp hxBD).1⟩))
  have hT := union_card_bound hc (S := T) (T := A)
    (fun _ hx => hb.1 (mem_inter.mp (mem_filter.mp hx).1).1)
    ha.1 (fun hx => hb.2.1 (mem_inter.mp (mem_filter.mp hx).1).1)
    ha.2.1 hdis'
  omega


theorem largeAvoider_inter_is_interval {n c h : ℕ} {A B D : Finset ℕ}
    (hc : c ∈ Icc 1 n) (hh : 2 ≤ h) (hn : 10*h ≤ 3*n+2)
    (ha : LargeAvoider n c h A) (hb : LargeAvoider n c h B)
    (hd : LargeAvoider n c h D) (hAB : NonemptyAP (A ∩ B))
    (hAD : NonemptyAP (A ∩ D)) (hBD : NonemptyAP (B ∩ D)) :
    ∃ a b, A ∩ B = Icc a b := by
  obtain ⟨a, d, k, hdp, hk, hab⟩ := hAB
  have hstep := largeAvoider_step_le_two hc hh hn ha hb hdp hk hab
  by_cases h1 : d = 1
  · subst d
    exact ⟨a, a+k-1, ap_step_one hk hab⟩
  have h2 : d = 2 := by omega
  subst d
  obtain ⟨u, e, l, hep, hl, had⟩ := hAD
  obtain ⟨v, f, m, hfp, hm, hbd⟩ := hBD
  have he := largeAvoider_step_le_two hc hh hn ha hd hep hl had
  have hf := largeAvoider_step_le_two hc hh hn hb hd hfp hm hbd
  by_cases he2 : e = 2
  · subst e
    exact (step_two_neighbors_impossible hc hh hn ha hb hd ⟨v,f,m,hfp,hm,hbd⟩ hab had).elim
  by_cases hf2 : f = 2
  · subst f
    have hba : ∀ x, x ∈ B ∩ A ↔ ∃ i < k, x = a + i*2 := by
      simpa only [inter_comm B A] using hab
    have hda : NonemptyAP (A ∩ D) := ⟨u,e,l,hep,hl,had⟩
    exact (step_two_neighbors_impossible hc hh hn hb ha hd hda hba hbd).elim
  have he1 : e = 1 := by omega
  have hf1 : f = 1 := by omega
  subst e f
  have hi := largeAvoider_triple_card hc ha hb hd
  have hn3 := (near_star_threshold_arithmetic hh hn).1
  have htr : A ∩ B ∩ D = Icc (max u v) (min (u+l-1) (v+m-1)) := by
    rw [inter_right_comm, show (A ∩ D) ∩ B = (A ∩ D) ∩ (B ∩ D) by
      ext x
      simp only [mem_inter]
      tauto, ap_step_one hl had, ap_step_one hm hbd]
    ext x
    simp [max_le_iff, le_min_iff, and_and_and_comm]
  have hlen : max u v + 1 ≤ min (u+l-1) (v+m-1) := by
    rw [htr, Nat.card_Icc] at hi
    omega
  have hx : max u v ∈ A ∩ B ∩ D := by rw [htr]; exact mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hy : max u v + 1 ∈ A ∩ B ∩ D := by rw [htr]; exact mem_Icc.mpr ⟨by omega, hlen⟩
  have hpx := ap_step_two_parity hab (mem_inter.mp hx).1
  have hpy := ap_step_two_parity hab (mem_inter.mp hy).1
  omega

theorem largeAvoider_family_inter_is_interval {n c h : ℕ} {G : Finset (Finset ℕ)}
    (hc : c ∈ Icc 1 n) (hh : 2 ≤ h) (hn : 10*h ≤ 3*n+2) (hG : 3 ≤ G.card)
    (hlarge : ∀ A ∈ G, LargeAvoider n c h A)
    (hap : ∀ A ∈ G, ∀ B ∈ G, A ≠ B → NonemptyAP (A ∩ B))
    {A B : Finset ℕ} (ha : A ∈ G) (hb : B ∈ G) (hne : A ≠ B) :
    ∃ a b, A ∩ B = Icc a b := by
  have hex : ∃ D ∈ G, D ∉ ({A,B} : Finset (Finset ℕ)) := by
    by_contra! hnex
    have hle := card_le_card (show G ⊆ {A,B} from fun x hx => hnex x hx)
    have htwo : ({A,B} : Finset (Finset ℕ)).card = 2 := by simp [hne]
    omega
  obtain ⟨D, hd, hdne⟩ := hex
  have hAD : A ≠ D := fun he => hdne (by simp [← he])
  have hBD : B ≠ D := fun he => hdne (by simp [← he])
  exact largeAvoider_inter_is_interval hc hh hn (hlarge A ha) (hlarge B hb) (hlarge D hd)
    (hap A ha B hb hne) (hap A ha D hd hAD) (hap B hb D hd hBD)


private theorem finite_interval_helly {ι : Type*} {G : Finset ι}
    (hG : G.Nonempty) (left right : ι → ℕ)
    (hpair : ∀ A ∈ G, ∀ B ∈ G, (Icc (left A) (right A) ∩ Icc (left B) (right B)).Nonempty) :
    ∃ a b, a ≤ b ∧ ∀ x, (∀ A ∈ G, x ∈ Icc (left A) (right A)) ↔ x ∈ Icc a b := by
  obtain ⟨A, hA, hleft⟩ := exists_max_image G left hG
  obtain ⟨B, hB, hright⟩ := exists_min_image G right hG
  obtain ⟨y, hy⟩ := hpair A hA B hB
  have hyA := mem_Icc.mp (mem_inter.mp hy).1
  have hyB := mem_Icc.mp (mem_inter.mp hy).2
  refine ⟨left A, right B, by omega, ?_⟩
  intro x
  simp only [mem_Icc]
  exact ⟨fun hx => ⟨(hx A hA).1, (hx B hB).2⟩,
    fun hx U hU => ⟨(hleft U hU).trans hx.1, hx.2.trans (hright U hU)⟩⟩

theorem largeAvoider_common_core {n c h : ℕ} {G : Finset (Finset ℕ)}
    (hc : c ∈ Icc 1 n) (hh : 2 ≤ h) (hn : 10*h ≤ 3*n+2) (hG : 3 ≤ G.card)
    (hlarge : ∀ A ∈ G, LargeAvoider n c h A)
    (hap : ∀ A ∈ G, ∀ B ∈ G, A ≠ B → NonemptyAP (A ∩ B)) :
    ∃ a b, a ≤ b ∧ ∀ x, (∀ A ∈ G, x ∈ A) ↔ x ∈ Icc a b := by
  classical
  obtain ⟨A, hA⟩ := card_pos.mp (show 0 < G.card by omega)
  let H := G.erase A
  have hH : H.Nonempty := card_pos.mp (by
    dsimp [H]
    rw [card_erase_of_mem hA]
    omega)
  have hinterval : ∀ B : Finset ℕ, ∃ l r, B ∈ H → A ∩ B = Icc l r := by
    intro B
    by_cases hb : B ∈ H
    · obtain ⟨hne, hmem⟩ := mem_erase.mp hb
      obtain ⟨l,r,he⟩ := largeAvoider_family_inter_is_interval hc hh hn hG hlarge hap hA hmem hne.symm
      exact ⟨l,r,fun _ => he⟩
    · exact ⟨0,0,fun h => (hb h).elim⟩
  choose left right he using hinterval
  have hn3 := (near_star_threshold_arithmetic hh hn).1
  have hmeet : ∀ B ∈ H, ∀ D ∈ H,
      (Icc (left B) (right B) ∩ Icc (left D) (right D)).Nonempty := by
    intro B hB D hD
    rw [← he B hB, ← he D hD]
    have hcard := largeAvoider_triple_card hc (hlarge A hA)
      (hlarge B (mem_erase.mp hB).2) (hlarge D (mem_erase.mp hD).2)
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (A ∩ B ∩ D).card by omega)
    exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1,
      mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).1, (mem_inter.mp hx).2⟩⟩⟩
  obtain ⟨a,b,hab,h⟩ := finite_interval_helly hH left right hmeet
  refine ⟨a,b,hab,fun x => ?_⟩
  rw [← h]
  constructor
  · intro hx B hB
    rw [← he B hB]
    exact mem_inter.mpr ⟨hx A hA, hx B (mem_erase.mp hB).2⟩
  · intro hx B hB
    by_cases heq : B = A
    · subst B
      obtain ⟨D,hD⟩ := hH
      exact (mem_inter.mp ((he D hD).symm ▸ hx D hD : x ∈ A ∩ D)).1
    · have hhB : B ∈ H := mem_erase.mpr ⟨heq,hB⟩
      have hxAB : x ∈ A ∩ B := (he B hhB).symm ▸ hx B hhB
      exact (mem_inter.mp hxAB).2

theorem private_outside_core_interval {A B : Finset ℕ} {z x : ℕ}
    (hz : z ∈ A ∩ B) (hx : x ∈ A)
    (hAB : ∃ a b, A ∩ B = Icc a b)
    (hout : ¬ Icc (min z x) (max z x) ⊆ A) : x ∉ B := by
  intro hxB
  obtain ⟨a,b,he⟩ := hAB
  have hz' := mem_Icc.mp (he ▸ hz)
  have hx' := mem_Icc.mp (he ▸ (mem_inter.mpr ⟨hx,hxB⟩ : x ∈ A ∩ B))
  apply hout
  intro y hy
  have hy' := mem_Icc.mp hy
  have hym : y ∈ Icc a b := mem_Icc.mpr
    ⟨(le_min hz'.1 hx'.1).trans hy'.1, hy'.2.trans (max_le hz'.2 hx'.2)⟩
  exact (mem_inter.mp (he.symm ▸ hym)).1


theorem largeAvoider_deficit_ge_two {n c h : ℕ} {A B : Finset ℕ}
    (hc : c ∈ Icc 1 n) (ha : LargeAvoider n c h A) (hb : LargeAvoider n c h B)
    (hne : A ≠ B) : 2 ≤ h := by
  by_contra! hh
  have hs (S : Finset ℕ) (hS : LargeAvoider n c h S) : S = (Icc 1 n).erase c := by
    have hsub : S ⊆ (Icc 1 n).erase c := fun x hx =>
      mem_erase.mpr ⟨fun e => hS.2.1 (e ▸ hx), hS.1 hx⟩
    refine eq_of_subset_of_card_le hsub ?_
    rw [card_erase_of_mem hc, Nat.card_Icc]
    have hhS := hS.2.2
    omega
  exact hne ((hs A ha).trans (hs B hb).symm)

theorem admissible_nearStar_core {n c h : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F) (hc : c ∈ Icc 1 n) (hn : 10*h ≤ 3*n+2)
    (hG : 3 ≤ (F.filter fun B => c ∉ B).card)
    (hsize : ∀ B ∈ F, c ∉ B → n ≤ B.card+h) :
    ∃ a b, a ≤ b ∧ ∀ x, (∀ B ∈ F, c ∉ B → x ∈ B) ↔ x ∈ Icc a b := by
  let G := F.filter fun B => c ∉ B
  change 3 ≤ G.card at hG
  have hlarge : ∀ B ∈ G, LargeAvoider n c h B := by
    intro B hB
    have ⟨hm, hd⟩ := mem_filter.mp hB
    exact ⟨fun x hx => mem_Icc.mpr (hF.1.1.1 B hm x hx), hd, hsize B hm hd⟩
  obtain ⟨A, hA, B, hB, hne⟩ := one_lt_card.mp (show 1 < G.card by omega)
  have hh := largeAvoider_deficit_ge_two hc (hlarge A hA) (hlarge B hB) hne
  obtain ⟨a,b,hab,he⟩ := largeAvoider_common_core hc hh hn hG hlarge (by
    intro A hA B hB hne
    exact hF.1.1.2 A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 hne)
  exact ⟨a,b,hab,fun x => (forall_congr' fun B => by simp [G, and_imp]).trans (he x)⟩


theorem avoider_misses_two_points_below_center {c z u v : ℕ} {G : Finset (Finset ℕ)}
    (hz : c < z) (hu : u < c) (hv : v < c) (hG : 3 ≤ G.card)
    (hmiss : ∀ A ∈ G, c ∉ A) (hcore : ∀ A ∈ G, z ∈ A)
    (hinterval : ∀ A ∈ G, ∀ B ∈ G, A ≠ B → ∃ a b, A ∩ B = Icc a b) :
    ∃ A ∈ G, u ∉ A ∧ v ∉ A := by
  have hprivate (x : ℕ) (hx : x < c) : (G.filter fun A => x ∈ A).card ≤ 1 := by
    apply card_le_one.mpr
    intro A hA B hB
    by_contra hne
    obtain ⟨hAG,hxA⟩ := mem_filter.mp hA
    obtain ⟨hBG,hxB⟩ := mem_filter.mp hB
    obtain ⟨a,b,he⟩ := hinterval A hAG B hBG hne
    have hxI : x ∈ Icc a b := he ▸ (mem_inter.mpr ⟨hxA,hxB⟩ : x ∈ A ∩ B)
    have hzI : z ∈ Icc a b := he ▸
      (mem_inter.mpr ⟨hcore A hAG,hcore B hBG⟩ : z ∈ A ∩ B)
    have hcI : c ∈ Icc a b := mem_Icc.mpr
      ⟨(mem_Icc.mp hxI).1.trans hx.le, hz.le.trans (mem_Icc.mp hzI).2⟩
    exact hmiss A hAG (mem_inter.mp (he.symm ▸ hcI)).1
  by_contra! hn
  have hsub : G ⊆ (G.filter fun A => u ∈ A) ∪ (G.filter fun A => v ∈ A) := by
    intro A hA
    by_cases huA : u ∈ A
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hA,huA⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hA,hn A hA huA⟩))
  have := (card_le_card hsub).trans (card_union_le _ _)
  have := hprivate u hu
  have := hprivate v hv
  omega

#print axioms avoider_misses_two_points_below_center
#print axioms admissible_nearStar_core
#print axioms largeAvoider_common_core
#print axioms private_outside_core_interval
#print axioms largeAvoider_family_inter_is_interval
#print axioms largeAvoider_triple_card
#print axioms largeAvoider_step_le_two

end Erdos272.Nonstarred
