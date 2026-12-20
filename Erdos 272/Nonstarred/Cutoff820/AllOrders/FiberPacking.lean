import Nonstarred.Cutoff820.AllOrders.FiberCut
import Nonstarred.Cutoff820.AllOrders.FiberFamily

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber
open Finset
open scoped Classical

variable {n N m k d u y t x p X E h Δ : ℕ} {F C : Finset (Finset ℕ)}
variable {P : Finset ℕ → Finset ℕ} {a : Finset ℕ → ℕ}

def SpanOK (N x m k d t p Δ E : ℕ) : Prop :=
  (∃ b, UnionTest N m (exteriorLength N m k d t) p b ∧ N-b ≤ E) ∨
  (∃ b, stockValue (b-1) (exteriorLength x m k d t) + Δ <
    stockValue x (exteriorLength x m k d t) ∧ x-b ≤ E)

def FarOK (v N ρ w q X : ℕ) : Prop :=
  4*q ≤ (v+1-ρ)^2 → ∃ j, w*(N-ρ-w)+tri j < q ∧ N-w-j ≤ X

def PriceOK (N x m k d t p Δ E X : ℕ) : Prop :=
  let h := max m (t*d)
  let ρ := (k-t)*d+1
  let w := (t-1)*d
  E ≤ X ∨ (2*t ≤ k+1 ∧
    ((∃ q, 0 < q ∧ q+stockValue N m ≤ p+stockValue N h ∧
        cutCap N q w ≤ X ∧ FarOK N N ρ w q X) ∨
     (∃ q, 2*h ≤ x+1 ∧ ρ ≤ x ∧ 0 < q ∧ q+Δ ≤ stockValue x h ∧
        (2*w < x+1 ∧ w*(x+1-w) < q ∧ cutCap x q w ≤ X) ∧ FarOK x N ρ w q X)))

theorem span_board (hF : Admissible n F) (hn : n ≤ N) (hx : x ≤ n)
    (hm : 1 ≤ m) (hp : p ≤ (longOrdinary F m).card)
    (hΔ : ∀ j, m ≤ j → stockValue n j ≤ (longOrdinary F j).card+Δ)
    (he : SpanOK N x m k d t p Δ E) :
    ∃ v, n ≤ v ∧ v ≤ N ∧ v ≤ ((longOrdinary F (exteriorLength v m k d t)).biUnion id).card+E := by
  rcases he with ⟨b,hb,hle⟩|⟨b,hb,hle⟩
  · have hh : m ≤ exteriorLength N m k d t := (le_max_left _ _).trans (le_max_left _ _)
    have := transfer_union (enlarge_board hF hn) hm hh hp hb
    exact ⟨N,hn,le_rfl,by omega⟩
  have hh : m ≤ exteriorLength n m k d t := (le_max_left _ _).trans (le_max_left _ _)
  have ht : n - ((longOrdinary F (exteriorLength n m k d t)).biUnion id).card ≤ x-b :=
    exterior_union (w := (k-t)*d) hF hx (hm.trans (le_max_left m (t*d)))
      (hΔ _ hh) hb
  exact ⟨n,le_rfl,hn,by omega⟩

theorem pitch_price (B : BlockClique n k d u y F C P a)
    (ht : t = cliqueWidth d u) (hd : 0 < d) (hn : n ≤ N) (hx : x ≤ n)
    (hm : 1 ≤ m) (hp : p ≤ (longOrdinary F m).card)
    (hΔ : ∀ j, m ≤ j → stockValue n j ≤ (longOrdinary F j).card+Δ)
    (he : C.card ≤ E) (hc : PriceOK N x m k d t p Δ E X) : C.card ≤ X := by
  have H : BlockClique N k d u y F C P a :=
    ⟨enlarge_board B.admiss hn,B.sub,B.core,B.large,B.rep,B.shared⟩
  let L := max m (t*d)
  have ml : m ≤ L := le_max_left _ _
  have tl : t*d ≤ L := le_max_right _ _
  rcases hc with h|⟨hk,h|h⟩
  · exact he.trans h
  · obtain ⟨q,hq,hs,hcut,hfar⟩ := h
    have hh := length_transfer H.admiss ml
    rw [stock_eval _ _ hm,stock_eval _ _ (hm.trans ml)] at hh
    have hq' : q ≤ (longOrdinary F L).card := by
      change q+stockValue N m ≤ p+stockValue N L at hs
      omega
    exact upper_cut (S := longOrdinary F L) H ht rfl rfl hk hd (filter_subset _ _)
      (fun _ hi => tl.trans (mem_filter.mp hi).2) hq hq' hcut hfar
  obtain ⟨q,hmid,hr,hq,hs,hcut,hfar⟩ := h
  exact lower_cut B ht rfl rfl hk hd tl hx hn hmid hr (hΔ L ml) hq hs hcut hfar

theorem sharp_mono {v : ℕ} (h : v ≤ N) : sharpLine v E d ≤ sharpLine N E d := by
  unfold sharpLine
  split
  · exact le_rfl
  unfold PitchPack.capacity
  exact min_le_min (Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le_sub_right h _)) _) le_rfl

def charge (N k d u E X : ℕ) :=
  splitCap N k d u X (sharpLine N E d) (min d (N-(k-1)*d))

set_option maxHeartbeats 1200000 in
theorem pitch_bound (hF : Admissible n F) (hc : C ⊆ crookedMembers F)
    (hn : n ≤ N) (hx : x ≤ n)
    (hm : 1 ≤ m) (hd : 0 < d) (ht : cliqueWidth d u ≤ k)
    (hp : p ≤ (longOrdinary F m).card)
    (hΔ : ∀ j, m ≤ j → stockValue n j ≤ (longOrdinary F j).card+Δ)
    (P : Finset ℕ → Finset ℕ) (a : Finset ℕ → ℕ)
    (hg : ∀ A ∈ C, CoreAt A (P A) d u)
    (hk : ∀ A ∈ C, k ≤ (P A).card)
    (hr : ∀ A ∈ C, ∀ x, x ∈ P A ↔ ∃ i < (P A).card, x = a A+i*d)
    (he : SpanOK N x m k d (cliqueWidth d u) p Δ E)
    (hX : PriceOK N x m k d (cliqueWidth d u) p Δ E X) :
    C.card ≤ charge N k d u E X := by
  obtain ⟨v,hv,hv',hsize⟩ := span_board hF hn hx hm hp hΔ he
  have H := enlarge_board hF hv
  let t := cliqueWidth d u
  let L := max m (t*d)
  let M := exteriorLength v m k d t
  let V := Icc 1 v \ (longOrdinary F M).biUnion id
  have h₂ : 2 ≤ t := Nat.le_add_right _ _
  have tk : t ≤ k := ht
  have tl : t*d ≤ L := le_max_right _ _
  have lm : L ≤ M := le_max_left _ _
  have tm := tl.trans lm
  have span : v ≤ M+(k-t)*d := by
    have : v-(k-t)*d ≤ M := le_max_right _ _
    omega
  have hf : C ⊆ F := hc.trans (filter_subset _ _)
  have start (A) (ha : A ∈ C) : block (a A) d k ⊆ P A := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (hr A ha _).mpr ⟨i,(mem_range.mp hi).trans_le (hk A ha),rfl⟩
  have board (A) (ha : A ∈ C) (x) (hx : x ∈ block (a A) d k) :=
    hF.1.1.1 _ (hf ha) x ((hg A ha).sub (start A ha hx))
  obtain ⟨R,hcard,hR⟩ := residues_of_starts (n := N-(k-1)*d) (C := C) (a := a) hd (by
    intro A ha
    have hlo := (board A ha _ (mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩)).1
    have hhi := (board A ha _ (mem_image.mpr ⟨k-1,mem_range.mpr (by omega),rfl⟩)).2
    simp only [zero_mul,add_zero] at hlo
    omega)
  have hB : FiniteSelection N k d u X (sharpLine N E d) F C P a V := by
    refine ⟨enlarge_board hF hn,hc,hd,ht,hg,hk,hr,?_,?_,?_⟩
    · intro A ha x hx
      refine mem_sdiff.mpr ⟨mem_Icc.mpr (H.1.1.1 _ (hf ha) _ (mem_sdiff.mp hx).1),?_⟩
      intro he
      obtain ⟨I,hi,he⟩ := mem_biUnion.mp he
      obtain ⟨hi,hsize⟩ := mem_filter.mp hi
      have hne : A ≠ I := fun e => (mem_filter.mp (hc ha)).2 (e.symm ▸ interval_ap H hi)
      obtain ⟨hi,l,r,rfl⟩ := mem_filter.mp hi
      change x ∈ Icc l r at he
      have hl := (H.1.1.1 _ hi l (mem_Icc.mpr ⟨le_rfl,by have := mem_Icc.mp he; omega⟩)).1
      have hhi := (H.1.1.1 _ hi r (mem_Icc.mpr ⟨by have := mem_Icc.mp he; omega,le_rfl⟩)).2
      exact disjoint_left.mp ((hg A ha).exterior H (hf ha) hi ht (start A ha) hl hhi
        (tm.trans hsize) (span.trans (Nat.add_le_add_right hsize _)) hne) hx he
    · intro Q hQ
      obtain ⟨c,l,r,hframe⟩ := ordinary_frame H
        (show longOrdinary F M ⊆ ordinaryRows F from filter_subset _ _)
      refine le_trans (line_bound hframe hd ?_ ?_ ?_ hsize) (sharp_mono hv')
      · exact fun _ hx => (mem_sdiff.mp (mem_inter.mp hx).2).1
      · exact fun _ hx _ hy => (hQ _ (mem_inter.mp hx).1 _ (mem_inter.mp hy).1).residue
      exact disjoint_left.mpr (fun _ hx => (mem_sdiff.mp (mem_inter.mp hx).2).2)
    · intro y
      let G := C.filter fun A => block y d t ⊆ P A
      have sub : G ⊆ C := filter_subset _ _
      have B : BlockClique n k d u y F G P a := by
        refine ⟨hF,sub.trans hc,fun A ha => hg A (sub ha),fun A ha => hk A (sub ha),?_,
          fun _ ha => (mem_filter.mp ha).2⟩
        intro A ha
        ext x
        simp only [hr A (sub ha),block,mem_image,mem_range]
        exact exists_congr fun _ => and_congr_right fun _ => eq_comm
      have D : BlockClique v k d u y F G P a :=
        ⟨H,B.sub,B.core,B.large,B.rep,B.shared⟩
      have bound := D.exterior_cap ht tm span (S := longOrdinary F M)
        (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
      change v ≤ ((longOrdinary F M).biUnion id).card+E at hsize
      have hG : G.card ≤ E := by omega
      exact pitch_price B rfl hd hn hx hm hp hΔ hG hX
  have result := hB.split_lines R hR
  rw [hcard] at result
  exact result

def pitchFirst (l k d : ℕ) := max l ((k-1)*d+1)

def PitchTests (N l m u p Δ : ℕ) (ext cap : ℕ → ℕ) : Prop :=
  let k := m-u
  ∀ d ∈ Icc 1 ((N-1)/(k-1)),
    SpanOK N (pitchFirst l k d) m k d (cliqueWidth d u) p Δ (ext d) ∧
    PriceOK N (pitchFirst l k d) m k d (cliqueWidth d u) p Δ (ext d) (cap d)

def pitchSum (N m u : ℕ) (ext cap : ℕ → ℕ) :=
  ∑ d ∈ Icc 1 ((N-1)/(m-u-1)), charge N (m-u) d u (ext d) (cap d)

/-- A pitch absent from the actual board contributes zero. When an owner
exists the board includes its full core and hence reaches pitchFirst. -/
theorem packing {l : ℕ} {G : Finset (Finset ℕ)} (hF : Admissible n F)
    (hl : l ≤ n) (hn : n ≤ N)
    (hm : 2*u+2 ≤ m) (hs : ∀ A ∈ crookedMembers F, A ∉ G → m ≤ A.card)
    (hp : p ≤ (longOrdinary F m).card)
    (hΔ : ∀ j, m ≤ j → stockValue n j ≤ (longOrdinary F j).card+Δ)
    {ext cap : ℕ → ℕ} (hv : PitchTests N l m u p Δ ext cap) :
    lowCount F G u ≤ pitchSum N m u ext cap := by
  let C := (crookedMembers F \ G).filter fun A => deficit A ≤ u
  have hc : C ⊆ crookedMembers F := (filter_subset _ _).trans sdiff_subset
  have hf : C ⊆ F := hc.trans (filter_subset _ _)
  let D := Icc 1 ((N-1)/(m-u-1))
  have info (A) : ∃ P d a, A ∈ C → CoreAt A P d u ∧ m-u ≤ P.card ∧ d ∈ D ∧
      ∀ x, x ∈ P ↔ ∃ i < P.card, x = a+i*d := by
    by_cases ha : A ∈ C
    · obtain ⟨B⟩ := layout_of_deficit (nonempty_iff_ne_empty.mpr (hF.1.2 A (hf ha)))
        (mem_filter.mp ha).2
      have hl := B.isCore.loss
      rw [card_sdiff B.isCore.sub] at hl
      have := hs A (hc ha) (mem_sdiff.mp (mem_filter.mp ha).1).2
      have hlen : m-u ≤ B.core.card := by omega
      have lo := (hF.1.1.1 _ (hf ha) _ (B.isCore.sub ((B.rep _).mpr ⟨0,by omega,rfl⟩))).1
      simp only [zero_mul,add_zero] at lo
      have hi := (hF.1.1.1 _ (hf ha) _ (B.isCore.sub ((B.rep _).mpr ⟨m-u-1,by omega,rfl⟩))).2
      exact ⟨B.core,B.pitch,B.start,fun _ => ⟨B.isCore,hlen,mem_Icc.mpr ⟨B.isCore.pos,
        (Nat.le_div_iff_mul_le (by omega : 0 < m-u-1)).mpr (by rw [mul_comm]; omega)⟩,B.rep⟩⟩
    exact ⟨∅,0,0,fun e => (ha e).elim⟩
  choose P d a g using info
  let S := fun t => C.filter fun A => d A = t
  have sub : C ⊆ D.biUnion S := fun A ha =>
    mem_biUnion.mpr ⟨_,(g A ha).2.2.1,mem_filter.mpr ⟨ha,rfl⟩⟩
  unfold pitchSum
  change C.card ≤ _
  refine ((card_le_card sub).trans card_biUnion_le).trans (sum_le_sum ?_)
  intro t ht
  have inc : S t ⊆ C := filter_subset _ _
  have hw := width_bound t u
  rcases (S t).eq_empty_or_nonempty with hempty|hex
  · rw [hempty,card_empty]
    exact Nat.zero_le _
  obtain ⟨A,ha⟩ := hex
  have hfirst : pitchFirst l (m-u) t ≤ n := by
    obtain ⟨hcore,hsize,_,hrep⟩ := g A (inc ha)
    have lo := (hF.1.1.1 _ (hf (inc ha)) _ (hcore.sub ((hrep _).mpr ⟨0,by omega,rfl⟩))).1
    have hi := (hF.1.1.1 _ (hf (inc ha)) _
      (hcore.sub ((hrep _).mpr ⟨m-u-1,by omega,rfl⟩))).2
    simp only [zero_mul,add_zero] at lo
    unfold pitchFirst
    rw [← (mem_filter.mp ha).2]
    omega
  obtain ⟨he,hX⟩ := hv t ht
  refine pitch_bound hF (inc.trans hc) hn hfirst (by omega) (mem_Icc.mp ht).1 (by omega)
    hp hΔ P a ?_ (fun A ha => (g A (inc ha)).2.1) ?_ he hX
  · intro A ha
    rw [← (mem_filter.mp ha).2]
    exact (g A (inc ha)).1
  · intro A ha
    rw [← (mem_filter.mp ha).2]
    exact (g A (inc ha)).2.2.2

def lossAt (pairCost : Bool) (m v : ℕ) :=
  if pairCost then triangleSum (m-2) else stockValue v 4 - stockValue v m

variable {r s c : ℕ} {K : Finset ℕ}

theorem Witness.loss_bound (H : Witness n r s c K F) {v : ℕ} {pairCost : Bool}
    (hv : n ≤ v) (hm : 4 ≤ m) (hr : pairCost → m ≤ r) :
    ordinary F ≤ lossAt pairCost m v + (longOrdinary F m).card := by
  unfold lossAt
  split
  · next h => exact (H.common (by omega : 2 ≤ m) (hr h)).2.2
  exact stock_loss H.family hv hm

theorem selected_bound {l price L : ℕ} {G : Finset (Finset ℕ)}
    (H : Witness n r s c K F) (hl : l ≤ n) (hn : n ≤ N)
    (hm : 2*u+2 ≤ m) (hm' : 4 ≤ m)
    (hs : ∀ A ∈ crookedMembers F, A ∉ G → m ≤ A.card)
    (hp : price*n^2 ≤ scale*ordinary F)
    {pairCost : Bool} (hr : pairCost → m ≤ r)
    (hd : stockValue n m - forced price n (lossAt pairCost m n) ≤ Δ)
    {ext cap : ℕ → ℕ}
    (hv : PitchTests N l m u (forced price l (lossAt pairCost m N)) Δ ext cap)
    (hc : pitchSum N m u ext cap ≤ L) : lowCount F G u ≤ L :=
  (packing H.family hl hn hm hs (forced_bound hl hp (H.loss_bound hn hm' hr))
    (missing_stock H.family hp (by omega) (H.loss_bound le_rfl hm' hr) hd) hv).trans hc

#print axioms Witness.loss_bound
#print axioms span_board
#print axioms pitch_price
#print axioms sharp_mono
#print axioms pitch_bound
#print axioms packing
#print axioms selected_bound

end Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber
