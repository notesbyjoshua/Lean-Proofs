import Nonstarred.Cutoff820.AllOrders.PivotStock
namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical
variable {n c d q : ℕ} {S F : Finset (Finset ℕ)}

/-- Choose a common site with room for the whole forbidden triangle.
The alternative on the right reverses the order of the endpoint coordinates. -/
theorem arm_site (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hd : 0 < d) (hSF : S ⊆ F) (hS : ∀ A ∈ S, APWithStep A d)
    (hmin : ∀ A ∈ S, c ∉ A → q+1 ≤ A.card) :
    ∃ v ∈ Icc 1 n, (∀ A ∈ S, v ∈ A) ∧
      (v = c ∨ ((∀ A ∈ S, c ∈ A → c ≤ v) ∧ q ≤ (n-v)/d) ∨
        ((∀ A ∈ S, c ∈ A → v ≤ c) ∧ q ≤ (v-1)/d)) := by
  by_cases all : ∀ A ∈ S, c ∈ A
  · exact ⟨c,hc,all,Or.inl rfl⟩
  push_neg at all
  obtain ⟨T,hT,ho⟩ := all
  obtain ⟨u,hu,hmem⟩ := shared_site hF hSF ⟨T,hT⟩ hd hS
  let K := (Icc 1 n).filter fun x => ∀ A ∈ S, x ∈ A
  have hk : K.Nonempty := ⟨u,mem_filter.mpr ⟨hu,hmem⟩⟩
  let l := K.min' hk
  let r := K.max' hk
  have hl : l ∈ K := min'_mem _ _
  have hr : r ∈ K := max'_mem _ _
  have left : ∃ A ∈ S, ∀ x ∈ A, l ≤ x := by
    by_contra! h
    have hprev (A) (ha : A ∈ S) : d < l ∧ l-d ∈ A := by
      obtain ⟨x,hx,hxl⟩ := h A ha
      obtain ⟨a,k,hk',rep⟩ := hS A ha
      obtain ⟨i,hi,he⟩ := (rep _).mp ((mem_filter.mp hl).2 A ha)
      obtain ⟨j,hj,hj'⟩ := (rep _).mp hx
      have hi' : 0 < i := by
        by_contra! hi'
        rw [show i=0 by omega,zero_mul] at he
        omega
      have ha' := (hF.1.1.1 A (hSF ha) _ ((rep _).mpr ⟨0,hk',rfl⟩)).1
      have := Nat.mul_le_mul_right d (show 1 ≤ i from hi')
      rw [one_mul] at this
      refine ⟨by omega,(rep _).mpr ⟨i-1,by omega,?_⟩⟩
      rw [Nat.sub_mul,one_mul]
      omega
    have := (hprev T hT).1
    have hm : l-d ∈ K := mem_filter.mpr ⟨mem_Icc.mpr (hF.1.1.1 T (hSF hT) _ (hprev T hT).2),
      fun A ha => (hprev A ha).2⟩
    have hle : l ≤ l-d := min'_le _ _ hm
    omega
  have right : ∃ A ∈ S, ∀ x ∈ A, x ≤ r := by
    by_contra! h
    have hnext (A) (ha : A ∈ S) : r+d ∈ A := by
      obtain ⟨x,hx,hxr⟩ := h A ha
      obtain ⟨a,k,_,rep⟩ := hS A ha
      obtain ⟨i,hi,he⟩ := (rep _).mp ((mem_filter.mp hr).2 A ha)
      obtain ⟨j,hj,hj'⟩ := (rep _).mp hx
      have hij : i < j := by
        by_contra! hle
        have := Nat.mul_le_mul_right d hle
        omega
      exact (rep _).mpr ⟨i+1,by omega,by rw [Nat.succ_mul]; omega⟩
    have hm : r+d ∈ K := mem_filter.mpr ⟨mem_Icc.mpr (hF.1.1.1 T (hSF hT) _ (hnext T hT)),hnext⟩
    have hle : r+d ≤ r := le_max' _ _ hm
    omega
  have span (A) (ha : A ∈ S) (ho' : c ∉ A) : ∃ x ∈ A, x+q*d ∈ A := by
    obtain ⟨a,k,hk',rep⟩ := hS A ha
    have he : A = (range k).image (fun i => a+i*d) := by
      ext t
      simp only [rep,mem_image,mem_range]
      exact exists_congr fun _ => and_congr_right fun _ => eq_comm
    have hh : q+1 ≤ k := (hmin _ ha ho').trans (by rw [he]; exact card_image_le.trans_eq (card_range k))
    exact ⟨a,(rep _).mpr ⟨0,hk',by simp⟩,(rep _).mpr ⟨q,hh,rfl⟩⟩
  by_cases h : (∀ A ∈ S, c ∈ A → c ≤ l)
  · refine ⟨l,(mem_filter.mp hl).1,(mem_filter.mp hl).2,?_⟩
    by_cases he : l = c
    · exact Or.inl he
    obtain ⟨A,ha,hstart⟩ := left
    obtain ⟨x,hx,hx'⟩ := span A ha (fun h' => he (le_antisymm (hstart c h') (h A ha h')))
    have := hstart x hx
    have := (hF.1.1.1 _ (hSF ha) _ hx').2
    exact Or.inr (Or.inl ⟨h,(Nat.le_div_iff_mul_le hd).mpr (by omega)⟩)
  push_neg at h
  obtain ⟨B,hB,hcB,hcl⟩ := h
  have hrc : r < c := by
    by_contra! h'
    apply ho
    obtain ⟨a,k,_,rep⟩ := hS T hT
    obtain ⟨i,hi,hi'⟩ := (rep _).mp ((mem_filter.mp hl).2 T hT)
    obtain ⟨j,hj,hj'⟩ := (rep _).mp ((mem_filter.mp hr).2 T hT)
    obtain ⟨b,m,_,rep'⟩ := hS B hB
    obtain ⟨p,hp,hp'⟩ := (rep' _).mp ((mem_filter.mp hl).2 B hB)
    obtain ⟨t,ht,ht'⟩ := (rep' _).mp hcB
    have ht₁ : p ≤ t := Nat.le_of_mul_le_mul_right (by omega : p*d ≤ t*d) hd
    have eq : c = a+(i+(t-p))*d := by
      rw [Nat.add_mul,Nat.sub_mul]
      have := Nat.mul_le_mul_right d ht₁
      omega
    have := Nat.le_of_mul_le_mul_right (by omega : (i+(t-p))*d ≤ j*d) hd
    exact (rep _).mpr ⟨_,by omega,eq⟩
  obtain ⟨A,ha,hend⟩ := right
  obtain ⟨x,hx,hx'⟩ := span A ha (fun h' => not_le_of_gt hrc (hend c h'))
  have := hend _ hx'
  have := (hF.1.1.1 _ (hSF ha) _ hx).1
  exact ⟨r,(mem_filter.mp hr).1,(mem_filter.mp hr).2,Or.inr (Or.inr
    ⟨fun _ _ _ => hrc.le,(Nat.le_div_iff_mul_le hd).mpr (by omega)⟩)⟩

#print axioms arm_site
end Erdos272.Nonstarred.Cutoff820.AllOrders
