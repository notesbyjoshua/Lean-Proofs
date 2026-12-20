import Nonstarred.Cutoff820.AllOrders.FiniteCaps
import Nonstarred.Cutoff820.AllOrders.FiniteIntervals
import Nonstarred.Cutoff820.AllOrders.FiniteSites
import Nonstarred.Cutoff820.AllOrders.FiniteCharges

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

variable {n k d u y v z t : ℕ} {F C G H : Finset (Finset ℕ)}
variable {P : Finset ℕ → Finset ℕ} {a : Finset ℕ → ℕ} {V U : Finset ℕ}

namespace BlockClique
variable (B : BlockClique n k d u y F G P a)
include B

theorem line : Line (G.biUnion P) d := by
  have ht : 2 ≤ cliqueWidth d u := Nat.le_add_right _ _
  have hy (A) (ha : A ∈ G) : y ∈ P A :=
    B.shared A ha (mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩)
  intro x hx s hs
  obtain ⟨A,ha,hx⟩ := mem_biUnion.mp hx
  obtain ⟨D,hd,hs⟩ := mem_biUnion.mp hs
  have p := (B.core A ha).line y (hy A ha) x hx
  have q := (B.core D hd).line y (hy D hd) s hs
  refine ⟨dvd_refl _,p.residue.symm.trans q.residue,?_⟩
  intro i hl hr hm
  by_cases e : min y x ≤ i ∧ i ≤ max y x
  · exact mem_biUnion.mpr ⟨A,ha,p.fill i e.1 e.2 (p.residue.trans hm)⟩
  exact mem_biUnion.mpr ⟨D,hd,q.fill i (by omega) (by omega) (p.residue.trans hm)⟩

theorem hit (hl : ∀ A ∈ G, A \ P A ⊆ V) (hs : (U ∩ V).card < G.card)
    (hm : ∀ A ∈ G, (A ∩ U).Nonempty) : (G.biUnion P ∩ U).Nonempty := by
  by_contra h
  have he (A) (ha : A ∈ G) : ∃ x ∈ A \ P A, x ∈ U ∩ V := by
    obtain ⟨x,hx⟩ := hm A ha
    obtain ⟨hx,hu⟩ := mem_inter.mp hx
    have hx' := mem_sdiff.mpr ⟨hx,show x ∉ P A from fun h' =>
      h ⟨x,mem_inter.mpr ⟨mem_biUnion.mpr ⟨A,ha,h'⟩,hu⟩⟩⟩
    exact ⟨x,hx',mem_inter.mpr ⟨hu,hl A ha hx'⟩⟩
  obtain ⟨D,_,hd,hs'⟩ := B.select he
  have hh := card_le_card (show D ⊆ U ∩ V from fun x hx => hs' x hx)
  omega

theorem heavy_contact (hl : ∀ A ∈ G, A \ P A ⊆ V)
    (hv : ∀ Q, Line Q d → (Q ∩ V).card ≤ v) (hg : v+u < G.card)
    {A : Finset ℕ} (ha : A ∈ F) (hA : CoreAt A (P A) d u) :
    (G.biUnion P ∩ A).Nonempty := by
  refine B.hit hl ?_ (fun D hd => admissible_members_meet B.admiss (mem_filter.mp (B.sub hd)).1 ha)
  have sub : A ∩ V ⊆ (P A ∩ V) ∪ (A \ P A) := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_inter.mp hx
    by_cases hp : x ∈ P A
    · exact mem_union_left _ (mem_inter.mpr ⟨hp,he⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hx,hp⟩)
  exact ((card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (hv _ hA.line) hA.loss))).trans_lt hg

/-- A clique disjoint from the core union of a heavy clique must
spend one label per owner there. -/
theorem external_charge {y' : ℕ} (D : BlockClique n k d u y' F H P a)
    (hl : ∀ A ∈ G, A \ P A ⊆ V) (hl' : ∀ A ∈ H, A \ P A ⊆ V)
    (hv : ∀ Q, Line Q d → (Q ∩ V).card ≤ v) (hg : v+u < G.card)
    (hdis : Disjoint (G.biUnion P) (H.biUnion P)) :
    H.card ≤ v ∧ ∀ A ∈ H, ((A \ P A) ∩ G.biUnion P).Nonempty := by
  have he (A) (ha : A ∈ H) : ∃ x ∈ A \ P A, x ∈ G.biUnion P ∩ V := by
    obtain ⟨x,hx⟩ := B.heavy_contact hl hv hg (mem_filter.mp (D.sub ha)).1 (D.core A ha)
    obtain ⟨hx,hm⟩ := mem_inter.mp hx
    have hx' := mem_sdiff.mpr ⟨hm,show x ∉ P A from fun ht =>
      disjoint_left.mp hdis hx (mem_biUnion.mpr ⟨A,ha,ht⟩)⟩
    exact ⟨x,hx',mem_inter.mpr ⟨hx,hl' A ha hx'⟩⟩
  obtain ⟨T,_,ht,hs⟩ := D.select he
  refine ⟨?_,?_⟩
  · rw [← ht]
    exact (card_le_card (show T ⊆ G.biUnion P ∩ V from fun x hx => hs x hx)).trans (hv _ B.line)
  · intro A ha
    obtain ⟨x,hx,hm⟩ := he A ha
    exact ⟨x,mem_inter.mpr ⟨hx,(mem_inter.mp hm).1⟩⟩
end BlockClique

/-- One site stabs every heavy clique, including all subcliques
which could survive a deletion. -/
theorem finite_pivot (P : Finset ℕ → Finset ℕ) (a : Finset ℕ → ℕ)
    (hl : ∀ A ∈ C, A \ P A ⊆ V) (hv : ∀ Q, Line Q d → (Q ∩ V).card ≤ v) :
    ∃ x : ℕ, ∀ G ⊆ C, ∀ y, BlockClique n k d u y F G P a → v+u < G.card → x ∈ G.biUnion P := by
  let D := C.powerset.filter fun G =>
    (∃ y, BlockClique n k d u y F G P a) ∧ v+u < G.card
  have info (G) : G ∈ D ↔ G ⊆ C ∧ (∃ y, BlockClique n k d u y F G P a) ∧ v+u < G.card := by
    simp only [D,mem_filter,mem_powerset]
  have pair (G) (hg : G ∈ D) (H) (hh : H ∈ D) : (G.biUnion P ∩ H.biUnion P).Nonempty := by
    obtain ⟨g,⟨_,B⟩,s⟩ := (info G).mp hg
    obtain ⟨i,⟨_,B'⟩,l⟩ := (info H).mp hh
    exact B.hit (fun A ha => hl A (g ha)) ((hv _ B'.line).trans_lt (by omega : v < G.card))
      (fun A ha => by
        rw [inter_comm]
        exact B'.heavy_contact (fun T ht => hl T (i ht)) hv l (mem_filter.mp (B.sub ha)).1 (B.core A ha))
  have lo (G) (hg : G ∈ D) : ∃ z ∈ G.biUnion P, ∀ y ∈ G.biUnion P, z ≤ y := by
    have ne := pair G hg G hg
    rw [inter_self] at ne
    exact ⟨_,min'_mem _ ne,fun y hy => min'_le _ y hy⟩
  choose! z hz le using lo
  rcases D.eq_empty_or_nonempty with e|ne
  · refine ⟨0,fun G hg y B hs => ?_⟩
    have := (info G).mpr ⟨hg,⟨y,B⟩,hs⟩
    simp [e] at this
  obtain ⟨H,hh,hm⟩ := exists_max_image D z ne
  refine ⟨z H,fun G hg y B hs => ?_⟩
  have g := (info G).mpr ⟨hg,⟨y,B⟩,hs⟩
  obtain ⟨_,⟨_,B'⟩,_⟩ := (info H).mp hh
  obtain ⟨s,hs'⟩ := pair G g H hh
  obtain ⟨gs,hs'⟩ := mem_inter.mp hs'
  have p := B.line _ (hz G g) _ gs
  have q := B'.line _ (hz H hh) _ hs'
  have := hm G g
  have := le H hh s hs'
  exact p.fill _ (by omega) (by omega) (p.residue.trans q.residue.symm)

#print axioms BlockClique.line
#print axioms BlockClique.hit
#print axioms BlockClique.heavy_contact
#print axioms BlockClique.external_charge
#print axioms finite_pivot
end Erdos272.Nonstarred.Cutoff820.AllOrders

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

variable {n k d t z D : ℕ} {C : Finset (Finset ℕ)}

/-- Group starts on a residue line in consecutive bins of k-t+1
positions. The last start in a bin witnesses a shared t-block. -/
theorem line_cliques (hd : 0 < d) (ht : 2 ≤ t) (hk : t ≤ k)
    (P : Finset ℕ → Finset ℕ) (a : Finset ℕ → ℕ)
    (hw : ∀ A ∈ C, block (a A) d k ⊆ P A)
    (hb : ∀ A ∈ C, P A ⊆ Icc 1 n)
    (hr : ∀ A ∈ C, ∀ B ∈ C, a A ≡ a B [MOD d])
    (hz : ∀ y, (C.filter fun A => block y d t ⊆ P A).card ≤ z) :
    C.card ≤ ((PitchPack.capacity n d-t+1)/(k-t+1))*z := by
  let m := k-t+1
  let q := fun A => (a A-1)/(m*d)
  let T := (PitchPack.capacity n d-t+1)/m
  have hm : 0 < m := by unfold m; omega
  have hmd := Nat.mul_pos hm hd
  let G := fun i => C.filter fun A => q A = i
  have hq (A) (ha : A ∈ C) : q A < T := by
    have he := (mem_Icc.mp (hb A ha (hw A ha
      (mem_image.mpr ⟨k-1,mem_range.mpr (by omega),rfl⟩)))).2
    have lo := (mem_Icc.mp (hb A ha (hw A ha
      (mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩)))).1
    simp only [zero_mul,add_zero] at lo
    have h : q A*m+(k-1) ≤ (n-1)/d := by
      apply (Nat.le_div_iff_mul_le hd).mpr
      rw [Nat.add_mul,Nat.mul_assoc]
      have := Nat.div_mul_le_self (a A-1) (m*d)
      unfold q
      omega
    apply (Nat.le_div_iff_mul_le hm).mpr
    rw [Nat.succ_mul]
    unfold PitchPack.capacity
    have he' : m = k-t+1 := rfl
    omega
  have sub : C ⊆ (range T).biUnion G := fun A ha =>
    mem_biUnion.mpr ⟨_,mem_range.mpr (hq A ha),mem_filter.mpr ⟨ha,rfl⟩⟩
  have cap (i) (_ : i ∈ range T) : (G i).card ≤ z := by
    rcases (G i).eq_empty_or_nonempty with e|hne
    · simp [e]
    obtain ⟨B,hB,hmax⟩ := exists_max_image (G i) a hne
    obtain ⟨hB,eb⟩ := mem_filter.mp hB
    apply le_trans _ (hz (a B))
    apply card_le_card
    intro A ha
    have hl := hmax A ha
    obtain ⟨ha,ea⟩ := mem_filter.mp ha
    obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' hl).mp (hr A ha B hB)
    rw [mul_comm] at hj
    have hu : a B-1 < (i+1)*(m*d) := (Nat.div_lt_iff_lt_mul hmd).mp
      (by change q B < _; omega)
    rw [Nat.succ_mul] at hu
    have hle : i*(m*d) ≤ a A-1 := by rw [← ea]; exact Nat.div_mul_le_self _ _
    have hpos := (mem_Icc.mp (hb A ha (hw A ha
      (mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩)))).1
    simp only [zero_mul,add_zero] at hpos
    have hj' : j < m := (Nat.mul_lt_mul_right hd).mp (by omega)
    refine mem_filter.mpr ⟨ha,?_⟩
    intro x hx
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    have := mem_range.mp hs
    have em : m = k-t+1 := rfl
    exact hw A ha (mem_image.mpr ⟨j+s,mem_range.mpr (by omega),by rw [Nat.add_mul]; omega⟩)
  have h := (card_le_card sub).trans (PitchPack.union_budget cap)
  rw [card_range] at h
  exact h

theorem finite_linear (P : Finset ℕ → Finset ℕ) (a : Finset ℕ → ℕ) (d : ℕ)
    (hr : ∀ A ∈ C, ∀ B ∈ C, (P A ∩ P B).Nonempty → a A % d = a B % d)
    (hz : ∀ r, (C.filter fun A => a A % d = r).card ≤ z)
    (ho : ((C ×ˢ C) \ coreHits C P).card ≤ D*C.card) :
    C.card ≤ z+D := by
  let G := fun A => ({A} : Finset _) ×ˢ (C.filter fun B => a B % d = a A % d)
  have h : coreHits C P ⊆ C.biUnion G := by
    rintro ⟨A,B⟩ h
    obtain ⟨hp,he⟩ := mem_filter.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    exact mem_biUnion.mpr ⟨A,ha,mem_product.mpr ⟨mem_singleton_self _,
      mem_filter.mpr ⟨hb,(hr A ha B hb he).symm⟩⟩⟩
  have hG (A) (_ : A ∈ C) : (G A).card ≤ z := by
    simpa only [G,card_product,card_singleton,one_mul] using hz (a A % d)
  have hi := (card_le_card h).trans (PitchPack.union_budget hG)
  have he := card_sdiff_add_card_eq_card (show coreHits C P ⊆ C ×ˢ C from filter_subset _ _)
  rw [card_product] at he
  by_cases hc : 0 < C.card
  · apply Nat.le_of_mul_le_mul_left _ hc
    rw [Nat.mul_add,mul_comm C.card D]
    omega
  omega

#print axioms line_cliques
#print axioms finite_linear
end Erdos272.Nonstarred.Cutoff820.AllOrders

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

/-- Separate the label multiplicity from the rest of the incidence count.
This retains the linear as well as the quadratic comparison. -/
theorem pitch_charges {n k d u z v g : ℕ} {F C : Finset (Finset ℕ)} {U : Finset ℕ}
    (hF : Admissible n F) (hc : C ⊆ F) (hd : 0 < d) (ht : cliqueWidth d u ≤ k)
    (P : Finset ℕ → Finset ℕ) (a : Finset ℕ → ℕ)
    (hk : ∀ A ∈ C, CoreAt A (P A) d u)
    (hl : ∀ A ∈ C, k ≤ (P A).card)
    (hr : ∀ A ∈ C, ∀ x, x ∈ P A ↔ ∃ i < (P A).card, x = a A+i*d)
    (hU : ∀ A ∈ C, P A ⊆ U)
    (hv : ∀ A ∈ C, ((A \ P A) ∩ U).card ≤ v)
    (hz : ∀ y, (C.filter fun A => block y d (cliqueWidth d u) ⊆ P A).card ≤ z)
    (hlabel : (∀ A ∈ C, block (a A) d k ⊆ P A) →
      ∀ x, (C.filter fun A => x ∈ A \ P A).card ≤ g) :
    let t := cliqueWidth d u
    let w := siteLimit n k d t * z
    let D := offBudget u v w z t g
    ((C ×ˢ C) \ coreHits C P).card ≤ D*C.card ∧
      (C.card < w ∨ C.card^2+C.card+w^2 ≤ (2*w+D)*C.card+w) := by
  intro t w D
  have ht' : 2 ≤ t := Nat.le_add_right _ _
  have tk : t ≤ k := ht
  have first (A) (ha : A ∈ C) : a A ∈ P A :=
    (hr A ha _).mpr ⟨0,by have := hl A ha; omega,by simp⟩
  have win (A) (ha : A ∈ C) (i b : ℕ) (hi : i+b ≤ (P A).card) :
      block (a A+i*d) d b ⊆ P A := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have := mem_range.mp hj
    exact (hr A ha _).mpr ⟨i+j,by omega,by rw [Nat.add_mul,add_assoc]⟩
  have start (A) (ha : A ∈ C) : block (a A) d k ⊆ P A := by
    simpa using win A ha 0 k (by simpa using hl A ha)
  have label := hlabel start
  have site (x) : (C.filter fun A => x ∈ P A).card ≤ w := by
    let G := C.filter fun A => x ∈ P A
    have sub : G ⊆ C := filter_subset _ _
    have cut (A) (ha : A ∈ G) : ∃ y, block y d k ⊆ P A ∧ x ∈ block y d k := by
      obtain ⟨i,hi,he⟩ := (hr A (sub ha) _).mp (mem_filter.mp ha).2
      let j := min i ((P A).card-k)
      have := hl A (sub ha)
      have h : j+k ≤ (P A).card := by unfold j; omega
      refine ⟨_,win A (sub ha) j k h,mem_image.mpr ⟨i-j,mem_range.mpr (by unfold j; omega),?_⟩⟩
      rw [add_assoc,← Nat.add_mul,Nat.add_sub_of_le (show j ≤ i from min_le_left _ _),he]
    choose! b hb hm using cut
    apply finite_site hd ht' tk P b hb _ hm
    · intro y
      exact (card_le_card (filter_subset_filter _ sub)).trans (hz y)
    · intro A ha
      exact (hk A (sub ha)).sub.trans fun x hx => mem_Icc.mpr (hF.1.1.1 A (hc (sub ha)) x hx)
  let Q := fun A => (P A).filter fun y => block y d t ⊆ P A
  have loss (A) (ha : A ∈ C) : (P A \ Q A).card ≤ t-1 := by
    have h := hl A ha
    have sub : Q A ⊆ P A := filter_subset _ _
    have lower : (P A).card-t+1 ≤ (Q A).card := by
      rw [← card_range ((P A).card-t+1)]
      apply card_le_card_of_injOn (fun i => a A+i*d)
      · intro i hi
        have := mem_range.mp hi
        exact mem_filter.mpr ⟨(hr A ha _).mpr ⟨i,by omega,rfl⟩,win A ha i t (by omega)⟩
      · intro i _ j _ e
        exact Nat.mul_right_cancel hd (Nat.add_left_cancel e)
    rw [card_sdiff sub]
    omega
  have short (x) : (C.filter fun A => x ∈ Q A).card ≤ z := by
    apply le_trans _ (hz x)
    apply card_le_card
    intro A ha
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp (mem_filter.mp ha).2).2⟩
  have hD := finite_off P Q U
    (fun _ ha _ hb => admissible_members_meet hF (hc ha) (hc hb))
    (fun A ha => ⟨_,first A ha⟩) (fun A ha => (hk A ha).loss) hv hU loss site short label
  refine ⟨hD,?_⟩
  rcases lt_or_ge C.card w with h|h
  · exact Or.inl h
  refine Or.inr (finite_quadratic P a first ?_ site h hD)
  intro A ha B hb he hm
  obtain ⟨y,hy⟩ := hm
  obtain ⟨hy,hb'⟩ := mem_inter.mp hy
  have hmod := ((hk A ha).line y hy _ (first A ha)).residue
  obtain ⟨i,_,e⟩ := (hr A ha y).mp hy
  exact ((hk B hb).line y hb' _ (first B hb)).fill _ (by omega) (by omega) hmod

/-- The quadratic part of the finite pitch comparison, using the
board-wide label multiplicity and an arbitrary bound on clique size. -/
theorem finite_pitch {n k d u z v : ℕ} {F C : Finset (Finset ℕ)} {U : Finset ℕ}
    (hF : Admissible n F) (hc : C ⊆ F) (hd : 0 < d) (ht : cliqueWidth d u ≤ k)
    (P : Finset ℕ → Finset ℕ) (a : Finset ℕ → ℕ)
    (hk : ∀ A ∈ C, CoreAt A (P A) d u)
    (hl : ∀ A ∈ C, k ≤ (P A).card)
    (hr : ∀ A ∈ C, ∀ x, x ∈ P A ↔ ∃ i < (P A).card, x = a A+i*d)
    (hU : ∀ A ∈ C, P A ⊆ U)
    (hv : ∀ A ∈ C, ((A \ P A) ∩ U).card ≤ v)
    (hz : ∀ y, (C.filter fun A => block y d (cliqueWidth d u) ⊆ P A).card ≤ z) :
    let t := cliqueWidth d u
    let w := siteLimit n k d t * z
    let g := labelLimit n k d t
    let D := offBudget u v w z t g
    C.card < w ∨ C.card^2+C.card+w^2 ≤ (2*w+D)*C.card+w := by
  refine (pitch_charges (g := labelLimit n k d (cliqueWidth d u)) hF hc hd ht P a
    hk hl hr hU hv hz ?_).2
  intro start x
  exact finite_label hF ((filter_subset _ _).trans hc) hd ht P a
    (fun A h => hk A (mem_filter.mp h).1) (fun A h => start A (mem_filter.mp h).1)
    (fun _ h => (mem_filter.mp h).2)

def rootCap (w D : ℕ) :=
  let y := 2*w-1+D
  max w ((y+Nat.sqrt (y*y-4*w*(w-1)))/2)

theorem root_cap {M w D : ℕ}
    (h : M < w ∨ M^2+M+w^2 ≤ (2*w+D)*M+w) : M ≤ rootCap w D := by
  let y := 2*w-1+D
  suffices M ≤ w ∨ M ≤ (y+Nat.sqrt (y*y-4*w*(w-1)))/2 from
    this.elim (fun e => e.trans (le_max_left _ _)) (fun e => e.trans (le_max_right _ _))
  by_cases hw : M ≤ w
  · exact Or.inl hw
  right
  have h := h.resolve_left (by omega)
  by_cases he : w = 0
  · subst w
    by_cases hm : M ≤ D
    · have hs : y ≤ Nat.sqrt (y*y-4*0*(0-1)) := Nat.le_sqrt.mpr (by simp)
      have hy : y = D := by unfold y; omega
      omega
    nlinarith only [h,show D < M from by omega,Nat.mul_le_mul_left M (show D ≤ M by omega)]
  have ey : y+1 = 2*w+D := by unfold y; omega
  by_cases hl : 2*M ≤ y
  · omega
  let s := 2*M-y
  have es : s+y = 2*M := by unfold s; omega
  have hs : s ≤ Nat.sqrt (y*y-4*w*(w-1)) := by
    apply Nat.le_sqrt.mpr
    apply Nat.le_sub_of_add_le
    have ew : 4*w*(w-1)+4*w = 4*w*w := by rw [← Nat.mul_succ,show (w-1).succ = w by omega]
    nlinarith only [h,congrArg (fun x => x*M) ey,ew,
      congrArg (fun x => x*x) es,congrArg (fun x => x*y) es]
  omega

def restrictedCap (n k d t u v z lines : ℕ) :=
  let c := (PitchPack.capacity n d-t+1)/(k-t+1)
  let w := siteLimit n k d t * z
  let g := min (labelLimit n k d t) (lines*c)
  let D := offBudget u v w z t g
  min (lines*(c*z)) (min (c*z+D) (rootCap w D))

/-- The three simultaneous bounds in the finite F comparison. -/
theorem restricted_pitch {n k d u z v : ℕ} {F C : Finset (Finset ℕ)} {U : Finset ℕ}
    (hF : Admissible n F) (hc : C ⊆ F) (hd : 0 < d) (ht : cliqueWidth d u ≤ k)
    (P : Finset ℕ → Finset ℕ) (a : Finset ℕ → ℕ)
    (hk : ∀ A ∈ C, CoreAt A (P A) d u)
    (hl : ∀ A ∈ C, k ≤ (P A).card)
    (hr : ∀ A ∈ C, ∀ x, x ∈ P A ↔ ∃ i < (P A).card, x = a A+i*d)
    (hU : ∀ A ∈ C, P A ⊆ U)
    (hv : ∀ A ∈ C, ((A \ P A) ∩ U).card ≤ v)
    (hz : ∀ y, (C.filter fun A => block y d (cliqueWidth d u) ⊆ P A).card ≤ z)
    (R : Finset ℕ) (hR : ∀ A ∈ C, a A % d ∈ R) :
    C.card ≤ restrictedCap n k d (cliqueWidth d u) u v z R.card := by
  let t := cliqueWidth d u
  let c := (PitchPack.capacity n d-t+1)/(k-t+1)
  let g := min (labelLimit n k d t) (R.card*c)
  have h := pitch_charges (g := g) hF hc hd ht P a hk hl hr hU hv hz (by
    intro start x
    exact finite_label_lines hF ((filter_subset _ _).trans hc) hd ht P a
      (fun A h => hk A (mem_filter.mp h).1) (fun A h => start A (mem_filter.mp h).1)
      (fun _ h => (mem_filter.mp h).2) R (fun A h => hR A (mem_filter.mp h).1))
  let G := fun r => C.filter fun A => a A % d = r
  have cap (r) : (G r).card ≤ c*z := by
    have sub : G r ⊆ C := filter_subset _ _
    apply line_cliques hd (show 2 ≤ t from Nat.le_add_right _ _) ht P a
    · intro A ha x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact (hr A (sub ha) _).mpr ⟨i,(mem_range.mp hi).trans_le (hl A (sub ha)),rfl⟩
    · intro A ha
      exact (hk A (sub ha)).sub.trans (fun x hx => mem_Icc.mpr (hF.1.1.1 _ (hc (sub ha)) _ hx))
    · intro A ha B hb
      exact (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    · intro y
      exact (card_le_card (filter_subset_filter _ sub)).trans (hz y)
  have cover : C ⊆ R.biUnion G := fun A ha =>
    mem_biUnion.mpr ⟨_,hR A ha,mem_filter.mpr ⟨ha,rfl⟩⟩
  refine le_min ((card_le_card cover).trans (PitchPack.union_budget (fun r _ => cap r)))
    (le_min (finite_linear P a d ?_ cap h.1) (root_cap h.2))
  intro A ha B hb hm
  obtain ⟨x,hx⟩ := hm
  obtain ⟨hx,hy⟩ := mem_inter.mp hx
  obtain ⟨i,_,hi⟩ := (hr A ha _).mp hx
  obtain ⟨j,_,hj⟩ := (hr B hb _).mp hy
  simpa using congrArg (fun y => y % d) (hi.symm.trans hj)

#print axioms pitch_charges
#print axioms root_cap
#print axioms restricted_pitch
#print axioms finite_pitch
end Erdos272.Nonstarred.Cutoff820.AllOrders
