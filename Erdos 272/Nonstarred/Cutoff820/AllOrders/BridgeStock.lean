import Nonstarred.Cutoff820.AllOrders.SmallWindow

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

variable {n r s k d u v : ℕ} {F S : Finset (Finset ℕ)} {A : Finset ℕ}

def lengthStock (M k : ℕ) := ∑ i ∈ Icc k M, min i (M+1-i)
def stepStock (n k : ℕ) := ∑ d ∈ Icc 2 ((n-1)/(k-1)), lengthStock ((n-1)/d+1) k

private theorem step_rep (hd : 0 < d) (h : APWithStep A d) :
    ∃ a, 0 < A.card ∧ ∀ x, x ∈ A ↔ ∃ i < A.card, x = a+i*d := by
  obtain ⟨a,l,hl,hr⟩ := h
  have he : A = (range l).image (fun i => a+i*d) := by
    ext x
    simp only [hr,mem_image,mem_range]
    exact exists_congr fun _ => and_congr_right fun _ => eq_comm
  have hc : A.card = l := by
    rw [he,card_image_of_injective,card_range]
    intro i j h
    exact (Nat.mul_left_inj hd.ne').mp (Nat.add_left_cancel h)
  exact ⟨a,by rwa [hc],by rwa [hc]⟩

private theorem step_limits (hF : Admissible n F) (ha : A ∈ F)
    (hd : 0 < d) (h : APWithStep A d) : (A.card-1)*d ≤ n-1 := by
  obtain ⟨a,hl,hr⟩ := step_rep hd h
  have hx := (hF.1.1.1 _ ha _ ((hr _).mpr ⟨0,hl,rfl⟩)).1
  have hy := (hF.1.1.1 _ ha _ ((hr _).mpr ⟨A.card-1,by omega,rfl⟩)).2
  omega

theorem exact_step_stock (hF : Admissible n F) (hs : S ⊆ F) (hd : 0 < d)
    (h : ∀ A ∈ S, k ≤ A.card ∧ APWithStep A d) :
    S.card ≤ lengthStock ((n-1)/d+1) k := by
  rcases S.eq_empty_or_nonempty with he|hn
  · simp [he]
  obtain ⟨v,hv,hm⟩ := shared_site hF hs hn hd (fun A ha => (h A ha).2)
  obtain ⟨hl,hr⟩ := mem_Icc.mp hv
  let L := (v-1)/d
  let R := (n-v)/d
  let M := (n-1)/d+1
  have hLR : L+R ≤ (n-1)/d := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [Nat.add_mul]
    have h₁ : L*d ≤ v-1 := Nat.div_mul_le_self _ _
    have h₂ : R*d ≤ n-v := Nat.div_mul_le_self _ _
    omega
  have rep (A) : ∃ a i : ℕ, A ∈ S → i < A.card ∧ v = a+i*d ∧ i ≤ L ∧
      A.card-1-i ≤ R ∧ ∀ x, x ∈ A ↔ ∃ j < A.card, x = a+j*d := by
    by_cases ha : A ∈ S
    · obtain ⟨a,h₁,h₂⟩ := step_rep hd (h A ha).2
      obtain ⟨i,hi,hv⟩ := (h₂ v).mp (hm A ha)
      have hx := (hF.1.1.1 _ (hs ha) _ ((h₂ _).mpr ⟨0,h₁,rfl⟩)).1
      have hy := (hF.1.1.1 _ (hs ha) _ ((h₂ _).mpr ⟨A.card-1,by omega,rfl⟩)).2
      refine ⟨a,i,fun _ => ⟨hi,hv,(Nat.le_div_iff_mul_le hd).mpr (by omega),
        (Nat.le_div_iff_mul_le hd).mpr ?_,h₂⟩⟩
      rw [Nat.sub_mul]
      omega
    exact ⟨0,0,fun h' => (ha h').elim⟩
  choose a i hi using rep
  let T := fun l => S.filter fun A => A.card = l
  have sub : S ⊆ (Icc k M).biUnion T := by
    intro A ha
    obtain ⟨ha',_,hl',hr',_⟩ := hi A ha
    exact mem_biUnion.mpr ⟨_,mem_Icc.mpr ⟨(h A ha).1,by unfold M; omega⟩,
      mem_filter.mpr ⟨ha,rfl⟩⟩
  refine ((card_le_card sub).trans card_biUnion_le).trans (sum_le_sum ?_)
  intro l _
  have hb : (T l).card ≤ (Icc (l-1-R) (min (l-1) L)).card := by
    apply card_le_card_of_injOn i
    · intro A ha
      obtain ⟨ha,he⟩ := mem_filter.mp ha
      obtain ⟨ha',_,hl',hr',_⟩ := hi A ha
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · intro A ha B hb he
      obtain ⟨ha,he₁⟩ := mem_filter.mp ha
      obtain ⟨hb,he₂⟩ := mem_filter.mp hb
      obtain ⟨_,h₁,_,_,r₁⟩ := hi A ha
      obtain ⟨_,h₂,_,_,r₂⟩ := hi B hb
      have he' : a A = a B := by rw [he] at h₁; omega
      ext x
      rw [r₁,r₂,he₁,he₂,he']
  by_cases he : l = 0
  · have hz : T l = ∅ := eq_empty_iff_forall_not_mem.mpr fun A ha => by
      obtain ⟨ha,hh⟩ := mem_filter.mp ha
      have := (hi A ha).1
      omega
    simp [hz]
  rw [Nat.card_Icc] at hb
  omega

theorem nonunit_step_stock (hF : Admissible n F) (hs : S ⊆ nonunitRows F) (hk : 2 ≤ k)
    (h : ∀ A ∈ S, k ≤ A.card) : S.card ≤ stepStock n k := by
  let T := fun d => S.filter fun A => APWithStep A d
  have hf : S ⊆ F := hs.trans (filter_subset _ _)
  have sub : S ⊆ (Icc 2 ((n-1)/(k-1))).biUnion T := by
    intro A ha
    obtain ⟨ha',_,⟨a,d,l,hd,hl,hr⟩,hno⟩ := mem_filter.mp (hs ha)
    have hd' : 2 ≤ d := by
      by_contra! hu
      have he : d = 1 := by omega
      subst d
      apply hno
      refine mem_filter.mpr ⟨ha',a,a+l-1,?_⟩
      ext x
      rw [hr,mem_Icc]
      constructor
      · rintro ⟨i,hi,rfl⟩
        omega
      · intro h'
        exact ⟨x-a,by omega,by omega⟩
    have hstep : APWithStep A d := ⟨a,l,hl,hr⟩
    have hm := (Nat.mul_le_mul_right d (Nat.sub_le_sub_right (h A ha) 1)).trans
      (step_limits hF ha' hd hstep)
    rw [mul_comm] at hm
    exact mem_biUnion.mpr ⟨d,mem_Icc.mpr ⟨hd',(Nat.le_div_iff_mul_le (by omega)).mpr hm⟩,
      mem_filter.mpr ⟨ha,hstep⟩⟩
  refine ((card_le_card sub).trans card_biUnion_le).trans (sum_le_sum ?_)
  intro d hd
  exact exact_step_stock hF ((filter_subset _ _).trans hf)
    (by have := (mem_Icc.mp hd).1; omega)
    (fun A ha => ⟨h A (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩)

/-- The t steps between the anchors restrict the admissible lengths
and leave at most l-t placements at length l. -/
def anchorStock (r g : ℕ) :=
  ∑ t ∈ (Icc 1 (r-2)).filter (fun t => t ∣ g), ∑ l ∈ Ico 3 r, (l-t)

theorem gap_stock (huv : u < v) (hS : ∀ A ∈ S, u ∈ A ∧ v ∈ A ∧ NonemptyAP A ∧
    3 ≤ A.card ∧ A.card < r) : S.card ≤ anchorStock r (v-u) := by
  let I := (Icc 1 (r-2)).filter (fun t => t ∣ v-u)
  let T := fun (t : ℕ) => (Ico 3 r).sigma (fun l => range (l-t))
  have rep (A) : ∃ t i a d : ℕ, A ∈ S →
      t ∈ I ∧ i < A.card-t ∧ v-u = t*d ∧ u = a+i*d ∧
      ∀ x, x ∈ A ↔ ∃ l < A.card, x = a+l*d := by
    by_cases ha : A ∈ S
    · obtain ⟨hu,hv,⟨a,d,l,hd,hl,hr⟩,h3,hk⟩ := hS A ha
      obtain ⟨b,_,hb⟩ := step_rep (A := A) hd ⟨a,l,hl,hr⟩
      obtain ⟨i,hi,he⟩ := (hb u).mp hu
      obtain ⟨j,hj,hf⟩ := (hb v).mp hv
      have hij : i < j := by
        by_contra! h
        have := Nat.mul_le_mul_right d h
        omega
      have eq : v-u = (j-i)*d := by rw [hf,he,Nat.add_sub_add_left,Nat.sub_mul]
      exact ⟨j-i,i,b,d,fun _ => ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
        ⟨d,eq⟩⟩,by omega,eq,he,hb⟩⟩
    exact ⟨0,0,0,0,fun h => (ha h).elim⟩
  choose t i a d h using rep
  have hc : S.card ≤ (I.sigma T).card := by
    apply card_le_card_of_injOn (fun A => ⟨t A,A.card,i A⟩)
    · intro A ha
      obtain ⟨ht,hi,_⟩ := h A ha
      exact mem_sigma.mpr ⟨ht,mem_sigma.mpr ⟨mem_Ico.mpr (hS A ha).2.2.2,mem_range.mpr hi⟩⟩
    · intro A ha B hb he
      have h₁ : t A = t B := congrArg (fun k : Σ _ : ℕ, Σ _ : ℕ, ℕ => k.1) he
      have h₂ : A.card = B.card := congrArg (fun k : Σ _ : ℕ, Σ _ : ℕ, ℕ => k.2.1) he
      have h₃ : i A = i B := congrArg (fun k : Σ _ : ℕ, Σ _ : ℕ, ℕ => k.2.2) he
      obtain ⟨ht,_,hg,hu,hA⟩ := h A ha
      obtain ⟨_,_,hg',hu',hB⟩ := h B hb
      have ht0 : 0 < t A := (mem_Icc.mp (mem_filter.mp ht).1).1
      rw [← h₁] at hg'
      have hd := (Nat.mul_right_inj ht0.ne').mp (hg.symm.trans hg')
      have h₄ : a A = a B := by rw [h₃,hd] at hu; omega
      ext x
      rw [hA,hB,h₄,hd,h₂]
  simpa only [card_sigma,card_range,T,I,anchorStock] using hc

theorem nonunit_direct (hF : Admissible n F) (hr : 2 ≤ r)
    (huv : u < v) (hp : ∀ A ∈ F, A.card < r → u ∈ A ∧ v ∈ A) :
    (nonunitRows F).card ≤ stepStock n r + anchorStock r (v-u) := by
  let S := nonunitRows F
  change S.card ≤ _
  rw [← filter_card_add_filter_neg_card_eq_card (s := S) (fun A => r ≤ A.card)]
  refine Nat.add_le_add (nonunit_step_stock hF (filter_subset _ _) hr
    (fun _ h => (mem_filter.mp h).2)) (gap_stock huv ?_)
  intro A ha
  obtain ⟨ha,hl⟩ := mem_filter.mp ha
  obtain ⟨hf,h3,hap,_⟩ := mem_filter.mp ha
  have hh := lt_of_not_ge hl
  exact ⟨(hp A hf hh).1,(hp A hf hh).2,hap,h3,hh⟩

theorem ordinary_stock (hF : Admissible n F) (hs : S ⊆ ordinaryRows F)
    (hk : ∀ A ∈ S, k ≤ A.card) : S.card ≤ lengthStock n k := by
  rcases S.eq_empty_or_nonempty with he|⟨A,ha⟩
  · simp [he]
  have sub : S ⊆ F := hs.trans (filter_subset _ _)
  obtain ⟨z,hz⟩ := nonempty_iff_ne_empty.mpr (hF.1.2 A (sub ha))
  have hn := hF.1.1.1 A (sub ha) z hz
  have h (B) (hb : B ∈ S) : k ≤ B.card ∧ APWithStep B 1 := by
    refine ⟨hk B hb,?_⟩
    obtain ⟨hb,x,y,rfl⟩ := mem_filter.mp (hs hb)
    obtain ⟨t,ht⟩ := nonempty_iff_ne_empty.mpr (hF.1.2 _ hb)
    have := mem_Icc.mp ht
    refine ⟨x,y+1-x,by omega,?_⟩
    intro i
    simp only [mem_Icc,mul_one]
    constructor
    · intro hi
      exact ⟨i-x,by omega,by omega⟩
    · rintro ⟨j,hj,rfl⟩
      omega
  simpa only [Nat.div_one,Nat.sub_add_cancel (show 1 ≤ n by omega)] using
    exact_step_stock hF sub (by decide : 0 < 1) h

theorem bridge_nonunit (hF : Admissible n F) (hr : 2 ≤ r)
    (huv : u < v) (hp : ∀ A ∈ F, A.card < r → u ∈ A ∧ v ∈ A)
    (hs : S ⊆ nonunitRows F) (h4 : ∀ A ∈ S, 4 ≤ A.card) :
    S.card ≤ min (stepStock n 4) (stepStock n r + r.choose 3) := by
  refine le_min (nonunit_step_stock hF hs (by decide) h4) ?_
  have hc := filter_card_add_filter_neg_card_eq_card (s := S) (fun A => r ≤ A.card)
  rw [← hc]
  refine Nat.add_le_add (nonunit_step_stock hF ((filter_subset _ _).trans hs) hr
    (fun _ h => (mem_filter.mp h).2)) (short_ap_through_anchors huv ?_)
  intro A ha
  obtain ⟨ha,hl⟩ := mem_filter.mp ha
  obtain ⟨hf,_,hap,_⟩ := mem_filter.mp (hs ha)
  have hh := lt_of_not_ge hl
  exact ⟨(hp A hf hh).1,(hp A hf hh).2,hap,hh⟩

#print axioms ordinary_stock
#print axioms bridge_nonunit
#print axioms exact_step_stock
#print axioms nonunit_step_stock
#print axioms gap_stock
#print axioms nonunit_direct
end Erdos272.Nonstarred.Cutoff820.AllOrders
