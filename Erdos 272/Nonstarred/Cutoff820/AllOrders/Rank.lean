import Nonstarred.Cutoff820.AllOrders.RunCover
import Nonstarred.Cutoff820.AllOrders.RunIndex
import Nonstarred.Cutoff820.AllOrders.LowClique

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset Run
open scoped Classical
variable {A : Finset ℕ} {r s : Run} {i j : ℕ}

theorem run_component (hr : r ∈ runs A) (hi : i < len r) :
    r.2 = component A (atSite r i) r.1 := by
  obtain ⟨_,_,x,hx,he⟩ := mem_filter.mp hr
  have hh := (site_rep hr _).mpr ⟨i,hi,rfl⟩
  exact he.trans (component_same hx (he ▸ hh))

theorem unique_edge (hr : r ∈ runs A) (hs : s ∈ runs A) (hi : i < len r) (hj : j < len s)
    (he : atSite r i = atSite s j) (he' : atSite r (i+1) = atSite s (j+1)) :
    r = s ∧ i = j := by
  rw [step,step,he] at he'
  have hd := Nat.add_left_cancel he'
  have eq : r = s := Prod.ext hd (by rw [run_component hr hi,run_component hs hj,he,hd])
  subst s
  exact ⟨rfl,(Nat.mul_left_inj (data hr).1.ne').mp (Nat.add_left_cancel he)⟩

def twoSlots (a : ℕ) :=
  ((range (a/2)).powersetCard 2).disjSum ((Ico (a/2) a).powersetCard 2)

private theorem two_count (m : ℕ) : 2*m.choose 2 + m = m^2 := by
  induction m with
  | zero => decide
  | succ k ih =>
    rw [Nat.choose_succ_succ' k 1,Nat.choose_one_right,show (1:ℕ)+1 = 2 from rfl]
    nlinarith

theorem twoSlots_card (a : ℕ) : (twoSlots a).card ≤ (a-1)^2/4 := by
  rw [twoSlots,card_disjSum,card_powersetCard,card_powersetCard,card_range,Nat.card_Ico]
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  let m := a/2
  rcases show a = 0 ∨ a = 2*m ∧ 0 < m ∨ a = 2*m+1 by unfold m; omega with h|⟨h,hp⟩|h
  · subst a; decide
  · rw [show a-a/2 = m by omega,show a/2 = m from rfl]
    nlinarith [two_count m,show a-1+1 = 2*m by omega,
      congrArg (fun t => t^2) (show a-1+1 = 2*m by omega)]
  · rw [show a-a/2 = m+1 by omega,show a/2 = m from rfl,show a-1 = 2*m by omega]
    nlinarith [two_count m,two_count (m+1)]

noncomputable def apSlot (A : Finset ℕ) (r : Run) (i : ℕ) : Finset ℕ ⊕ Finset ℕ :=
  if idx A (atSite r (i+1)) < A.card/2 then
    .inl {idx A (atSite r i),idx A (atSite r (i+1))}
  else .inr {idx A (atSite r (i+1)),idx A (atSite r (i+2))}

theorem step_idx (hr : r ∈ runs A) (hi : i < len r) :
    idx A (atSite r i) < idx A (atSite r (i+1)) := by
  apply idx_lt (site_mem hr hi)
  rw [step]
  exact Nat.lt_add_of_pos_right (data hr).1

private theorem slots_eq {a b c d : ℕ} (h : a < b) (g : c < d)
    (e : ({a,b} : Finset ℕ) = {c,d}) : a = c ∧ b = d := by
  have ha : a ∈ ({c,d} : Finset ℕ) := by rw [← e]; simp
  have hb : b ∈ ({c,d} : Finset ℕ) := by rw [← e]; simp
  simp only [mem_insert,mem_singleton] at ha hb
  omega

theorem index_edge (hr : r ∈ runs A) (hs : s ∈ runs A)
    (hi : i+1 < len r) (hj : j+1 < len s)
    (he : ({idx A (atSite r i),idx A (atSite r (i+1))} : Finset ℕ) =
      {idx A (atSite s j),idx A (atSite s (j+1))}) : r = s ∧ i = j := by
  have hi' : i < len r := by omega
  have hj' : j < len s := by omega
  obtain ⟨a,b⟩ := slots_eq (step_idx hr hi') (step_idx hs hj') he
  exact unique_edge hr hs hi' hj' (idx_inj (site_mem hr hi') (site_mem hs hj') a)
    (idx_inj (site_mem hr hi) (site_mem hs hj) b)

theorem run_stock (A : Finset ℕ) :
    (∑ r ∈ runs A, (len r-2)) ≤ (A.card-1)^2/4 := by
  let X := (runs A).sigma (fun r => range (len r-2))
  have h : X.card ≤ (twoSlots A.card).card := by
    apply card_le_card_of_injOn (fun p : Σ _ : Run, ℕ => apSlot A p.1 p.2)
    · rintro ⟨r,i⟩ hp
      obtain ⟨hr,hi⟩ := mem_sigma.mp hp
      change r ∈ runs A at hr
      change i ∈ range (len r-2) at hi
      have := mem_range.mp hi
      have a := step_idx hr (show i < len r by omega)
      have b := step_idx hr (show i+1 < len r by omega)
      change idx A (atSite r (i+1)) < idx A (atSite r (i+2)) at b
      have c := idx_bound (site_mem hr (show i+2 < len r by omega))
      change apSlot A r i ∈ _
      unfold apSlot
      split
      · apply inl_mem_disjSum.mpr
        exact mem_powersetCard.mpr ⟨insert_subset (mem_range.mpr (by omega))
          (singleton_subset_iff.mpr (mem_range.mpr (by omega))),card_pair a.ne⟩
      · apply inr_mem_disjSum.mpr
        exact mem_powersetCard.mpr ⟨insert_subset (mem_Ico.mpr (by omega))
          (singleton_subset_iff.mpr (mem_Ico.mpr (by omega))),card_pair b.ne⟩
    · rintro ⟨r,i⟩ hp ⟨s,j⟩ hq he
      obtain ⟨hr,hi⟩ := mem_sigma.mp hp
      obtain ⟨hs,hj⟩ := mem_sigma.mp hq
      change r ∈ runs A at hr
      change i ∈ range (len r-2) at hi
      change s ∈ runs A at hs
      change j ∈ range (len s-2) at hj
      rw [mem_range] at hi hj
      change apSlot A r i = apSlot A s j at he
      unfold apSlot at he
      split_ifs at he
      · obtain ⟨rfl,rfl⟩ := index_edge (i := i) (j := j) hr hs (by omega) (by omega) (Sum.inl.inj he)
        rfl
      · obtain ⟨e,f⟩ := index_edge (i := i+1) (j := j+1) hr hs (by omega) (by omega) (Sum.inr.inj he)
        subst s
        have : i = j := by omega
        subst j
        rfl
  simpa [X,card_sigma] using h.trans (twoSlots_card A.card)

#print axioms run_stock
end Erdos272.Nonstarred.Cutoff820.AllOrders
namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset Run
open scoped Classical

def edgeBudget (a h : ℕ) := ∑ i ∈ Ico 1 a, (h-i)*(a-i)
def runWeight (a h u : ℕ) := (u-1)*h-(a-1)
noncomputable def deltaIdx (A : Finset ℕ) (r : Run) (i : ℕ) :=
  idx A (atSite r (i+1)) - idx A (atSite r i)

variable {A : Finset ℕ} {r : Run}

theorem run_weight_le (hr : r ∈ runs A) (h : ℕ) :
    runWeight A.card h (len r) ≤ ∑ i ∈ range (len r-1), (h-deltaIdx A r i) := by
  have aux (m : ℕ) (hm : m < len r) :
      m*h ≤ (∑ i ∈ range m, (h-deltaIdx A r i)) + idx A (atSite r m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hm' : m < len r := by omega
      have := step_idx hr hm'
      specialize ih hm'
      rw [sum_range_succ,Nat.succ_mul]
      unfold deltaIdx at *
      omega
  have hl := (data hr).2.2.1
  have hm : len r-1 < len r := by omega
  have := aux _ hm
  have := idx_bound (site_mem hr hm)
  unfold runWeight
  omega

abbrev EdgeKey := Σ _ : Run, ℕ
noncomputable def edgeCode (A : Finset ℕ) (p : EdgeKey) : Σ _ : ℕ, ℕ :=
  ⟨deltaIdx A p.1 p.2,idx A (atSite p.1 p.2)⟩

theorem weight_stock (A : Finset ℕ) (h : ℕ) :
    (∑ r ∈ runs A, runWeight A.card h (len r)) ≤ edgeBudget A.card h := by
  let E := (runs A).sigma (fun r => range (len r-1))
  let S := (Ico 1 A.card).sigma (fun i => range (A.card-i))
  let w : (Σ _ : ℕ, ℕ) → ℕ := fun p => h-p.1
  have sub : E.image (edgeCode A) ⊆ S := by
    intro p hp
    obtain ⟨⟨r,i⟩,he,rfl⟩ := mem_image.mp hp
    obtain ⟨hr,hi⟩ := mem_sigma.mp he
    change r ∈ runs A at hr
    change i ∈ range (len r-1) at hi
    rw [mem_range] at hi
    have hl := step_idx hr (show i < len r by omega)
    have hb := idx_bound (site_mem hr (show i+1 < len r by omega))
    simp only [S,edgeCode,mem_sigma,mem_Ico,mem_range,deltaIdx]
    omega
  have hinj : Set.InjOn (edgeCode A) E := by
    rintro ⟨r,i⟩ hp ⟨s,j⟩ hq he
    obtain ⟨hr,hi⟩ := mem_sigma.mp hp
    obtain ⟨hs,hj⟩ := mem_sigma.mp hq
    change r ∈ runs A at hr
    change i ∈ range (len r-1) at hi
    change s ∈ runs A at hs
    change j ∈ range (len s-1) at hj
    rw [mem_range] at hi hj
    have a := congrArg Sigma.fst he
    have b := congrArg (fun p : Σ _ : ℕ, ℕ => p.2) he
    change idx A (atSite r i) = idx A (atSite s j) at b
    change deltaIdx A r i = deltaIdx A s j at a
    unfold deltaIdx at a
    have := step_idx hr (show i < len r by omega)
    have := step_idx hs (show j < len s by omega)
    have c : idx A (atSite r (i+1)) = idx A (atSite s (j+1)) := by omega
    obtain ⟨e,f⟩ := index_edge (i := i) (j := j) hr hs (by omega) (by omega) (by rw [b,c])
    subst s
    subst j
    rfl
  have hb : ∑ p ∈ E.image (edgeCode A), w p ≤ ∑ p ∈ S, w p :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  rw [sum_image hinj] at hb
  have he : ∑ p ∈ S, w p = edgeBudget A.card h := by
    unfold S edgeBudget
    rw [sum_sigma]
    apply sum_congr rfl
    intro i _
    simp [w,mul_comm]
  rw [he] at hb
  unfold E at hb
  rw [sum_sigma] at hb
  exact (sum_le_sum (fun _ hr => run_weight_le hr h)).trans hb

#print axioms weight_stock
end Erdos272.Nonstarred.Cutoff820.AllOrders

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset Run
open scoped Classical

theorem run_ratio {u k : ℕ} (hu : 3 ≤ u) (hk : u ≤ k) :
    (k-2)*runValue u ≤ runValue k*(u-2) := by
  have hsub : Ico 2 u ⊆ Ico 2 k := Ico_subset_Ico_right hk
  unfold runValue
  rw [mul_sum,sum_mul]
  refine le_trans (sum_le_sum (s := Ico 2 u) (g := fun b => (k-b)*b.totient*(u-2)) ?_)
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _))
  intro b hb
  obtain ⟨hl,hr⟩ := mem_Ico.mp hb
  have h : (k-2)*(u-b) ≤ (k-b)*(u-2) := by
    have e : k-2 = (k-b)+(b-2) := by omega
    have f : u-2 = (u-b)+(b-2) := by omega
    rw [e,f]
    nlinarith only [Nat.mul_le_mul_right (b-2) (show u-b ≤ k-b by omega)]
  dsimp only
  rw [← mul_assoc,mul_right_comm (k-b)]
  exact Nat.mul_le_mul_right _ h

def rankStock (a : ℕ) := (a-1)^2/4

theorem rank_bound (A : Finset ℕ) {D v w h : ℕ}
    (price : ∀ u, 3 ≤ u → u ≤ longest A →
      D*runValue u ≤ v*(u-2) + w*runWeight A.card h u) :
    D*(A.card.choose 3 - (intrinsic A).card) ≤
      v*rankStock A.card + w*edgeBudget A.card h := by
  have hc := run_cover A
  have he := Nat.mul_le_mul_left D
    (show A.card.choose 3 - (intrinsic A).card ≤ ∑ r ∈ runs A, runValue (len r) by omega)
  have hs := sum_le_sum (s := runs A) (fun r hr =>
    price (len r) (data hr).2.2.1 (data hr).2.2.2.1)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hs
  exact he.trans (hs.trans (Nat.add_le_add (Nat.mul_le_mul_left v (run_stock A))
    (Nat.mul_le_mul_left w (weight_stock A h))))

def plainRank (a k : ℕ) :=
  a.choose 3 - (rankStock a * runValue k)/(k-2)

theorem plain_rank_price (A : Finset ℕ) :
    plainRank A.card (longest A) ≤ (intrinsic A).card := by
  unfold plainRank
  by_cases hk : 3 ≤ longest A
  · have h := rank_bound A (D := longest A-2) (v := runValue (longest A)) (w := 0) (h := 0)
      (fun u hu hle => (run_ratio hu hle).trans (Nat.le_add_right _ _))
    rw [zero_mul,add_zero,mul_comm (runValue _),mul_comm (longest A-2)] at h
    have := (Nat.le_div_iff_mul_le (show 0 < longest A-2 by omega)).mpr h
    omega
  · have h := run_cover A
    have he : runs A = ∅ := eq_empty_iff_forall_not_mem.mpr fun r hr => by
      have := (data hr).2.2.1.trans (data hr).2.2.2.1
      omega
    rw [he,sum_empty] at h
    exact (Nat.sub_le _ _).trans (by simpa using h)

def weightDen (a k h : ℕ) := (k-1)*h-(a-1)
def weightedRank (a k h v : ℕ) :=
  a.choose 3 - (v*rankStock a + runValue k*edgeBudget a h)/weightDen a k h

theorem weighted_rank_price (A : Finset ℕ) {h v : ℕ}
    (hd : 0 < weightDen A.card (longest A) h)
    (price : ∀ u, 3 ≤ u → u ≤ longest A →
      weightDen A.card (longest A) h * runValue u ≤
        v*(u-2) + runValue (longest A)*runWeight A.card h u) :
    weightedRank A.card (longest A) h v ≤ (intrinsic A).card := by
  have hb := rank_bound A price
  rw [mul_comm (weightDen _ _ _)] at hb
  have := (Nat.le_div_iff_mul_le hd).mpr hb
  unfold weightedRank
  omega

#print axioms plain_rank_price
#print axioms weighted_rank_price
end Erdos272.Nonstarred.Cutoff820.AllOrders
