import Nonstarred.Cutoff820.AllOrders.ArmSite
import Mathlib.Data.Finset.Sigma
namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

private theorem loss_sq (q h : ℕ) :
    q^2 ≤ 2*(∑ i ∈ range h, (q-i)) + (q-h)^2 := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ]
    rcases le_or_gt q h with e|e
    · rw [Nat.sub_eq_zero_of_le e] at ih
      rw [Nat.sub_eq_zero_of_le e,Nat.sub_eq_zero_of_le (by omega : q ≤ h+1)]
      omega
    · rw [show q-h = q-(h+1)+1 by omega] at ih ⊢
      nlinarith

variable {n c d q : ℕ} {S F : Finset (Finset ℕ)}

private theorem save_slots {L R h : ℕ} (hh : h ≤ L) (hr : h = 0 ∨ q ≤ R)
    (f g : Finset ℕ → ℕ) (hinj : Set.InjOn (fun A => (f A,g A)) ↑S)
    (hfit : ∀ A ∈ S, f A ≤ L ∧ g A ≤ R ∧ (h ≤ f A ∨ q ≤ f A+g A)) :
    2*S.card + q^2 ≤ 2*((L+1)*(R+1)) + (q-h)^2 := by
  let U := (range (L+1)).sigma fun _ => range (R+1)
  let V := (range h).sigma fun i => range (q-i)
  have hv : V ⊆ U := by
    intro p hp
    simp only [U,V,mem_sigma,mem_range] at hp ⊢
    omega
  have hs : S.card ≤ (U \ V).card := by
    apply card_le_card_of_injOn (fun A => (⟨f A,g A⟩ : Σ _ : ℕ, ℕ))
    · intro A ha
      have := hfit A ha
      simp only [U,V,mem_sdiff,mem_sigma,mem_range]
      omega
    · intro A ha B hb he
      apply hinj ha hb
      exact congrArg (fun p : Σ _ : ℕ, ℕ => (p.1,p.2)) he
  have he := card_sdiff_add_card_eq_card hv
  have hU : U.card = (L+1)*(R+1) := by simp [U,card_sigma]
  have hV : V.card = ∑ i ∈ range h, (q-i) := by simp [V,card_sigma]
  have := loss_sq q h
  omega

set_option maxHeartbeats 900000 in
theorem arm_slots (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hd : 0 < d) (hSF : S ⊆ F) (hS : ∀ A ∈ S, APWithStep A d)
    (hmin : ∀ A ∈ S, c ∉ A → q+1 ≤ A.card) :
    ∃ L R h : ℕ, L+R ≤ (n-1)/d ∧ min L R ≤ (min (c-1) (n-c))/d+h ∧
      2*S.card + q^2 ≤ 2*((L+1)*(R+1)) + (q-h)^2 := by
  obtain ⟨v,hv,hmem,hdir⟩ := arm_site hF hc hd hSF hS hmin
  let L := (v-1)/d
  let R := (n-v)/d
  let a := min (c-1) (n-c)
  let h := min L R - a/d
  have hLR : L+R ≤ (n-1)/d := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [Nat.add_mul]
    have := mem_Icc.mp hv
    have : L*d ≤ v-1 := Nat.div_mul_le_self _ _
    have : R*d ≤ n-v := Nat.div_mul_le_self _ _
    omega
  refine ⟨L,R,h,hLR,by change min L R ≤ a/d+h; unfold h; omega,?_⟩
  have rep (A : Finset ℕ) : ∃ b k i : ℕ, A ∈ S → i < k ∧ v = b+i*d ∧
      A.card ≤ k ∧ ∀ t, t ∈ A ↔ ∃ j < k, t = b+j*d := by
    by_cases ha : A ∈ S
    · obtain ⟨b,k,_,hr⟩ := hS A ha
      obtain ⟨i,hi,he⟩ := (hr v).mp (hmem A ha)
      have eq : A = (range k).image (fun j => b+j*d) := by
        ext t
        simp only [hr,mem_image,mem_range]
        exact exists_congr fun _ => and_congr_right fun _ => eq_comm
      exact ⟨b,k,i,fun _ => ⟨hi,he,by rw [eq]; exact card_image_le.trans_eq (card_range k),hr⟩⟩
    · exact ⟨0,0,0,fun hf => (ha hf).elim⟩
  choose b k i hr using rep
  let j := fun A => k A-1-i A
  have hi : Set.InjOn (fun A => (i A,j A)) ↑S := by
    intro A ha B hb he
    obtain ⟨hi,he₁,_,h₁⟩ := hr A ha
    obtain ⟨hj,he₂,_,h₂⟩ := hr B hb
    have hx : i A = i B := congrArg Prod.fst he
    have hy : k A-1-i A = k B-1-i B := congrArg Prod.snd he
    rw [hx] at he₁
    ext x
    rw [h₁,h₂,show b A = b B by omega,show k A = k B by omega]
  have fit (A) (ha : A ∈ S) :
      i A ≤ L ∧ j A ≤ R ∧ (c ∉ A → q ≤ i A+j A) ∧
      (c ∈ A → v ≤ c + i A*d ∧ c ≤ v + j A*d) := by
    obtain ⟨hi,he,hk,hrep⟩ := hr A ha
    have hl := (hF.1.1.1 _ (hSF ha) _ ((hrep _).mpr ⟨0,by omega,rfl⟩)).1
    have hu := (hF.1.1.1 _ (hSF ha) _ ((hrep _).mpr ⟨k A-1,by omega,rfl⟩)).2
    have hj : v+j A*d = b A+(k A-1)*d := by
      unfold j
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right d (show i A ≤ k A-1 by omega)
      omega
    refine ⟨(Nat.le_div_iff_mul_le hd).mpr (by omega),(Nat.le_div_iff_mul_le hd).mpr (by omega),?_,?_⟩
    · intro ho
      have := hmin _ ha ho
      unfold j
      omega
    · intro hc'
      obtain ⟨t,ht,ht'⟩ := (hrep c).mp hc'
      have := Nat.mul_le_mul_right d (show t ≤ k A-1 by omega)
      omega
  have hm : min L R*d ≤ v-1 ∧ min L R*d ≤ n-v :=
    ⟨(Nat.mul_le_mul_right d (min_le_left L R)).trans (Nat.div_mul_le_self _ _),
      (Nat.mul_le_mul_right d (min_le_right L R)).trans (Nat.div_mul_le_self _ _)⟩
  have gap (u : ℕ) (hu : min L R*d ≤ a + u*d) : h ≤ u := by
    suffices min L R-u ≤ a/d by unfold h; omega
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [Nat.sub_mul]
    omega
  rcases hdir with he|⟨hor,hq⟩|⟨hor,hq⟩
  · have hz : h = 0 := Nat.eq_zero_of_le_zero (gap 0 (by unfold a; omega))
    exact save_slots ((Nat.sub_le _ _).trans (min_le_left _ _) : h ≤ L) (Or.inl hz) i j hi
      (fun A ha => ⟨(fit A ha).1,(fit A ha).2.1,Or.inl (by omega)⟩)
  · apply save_slots ((Nat.sub_le _ _).trans (min_le_left _ _) : h ≤ L) (Or.inr hq) i j hi
    intro A ha
    obtain ⟨hl,hr,hq',hc'⟩ := fit A ha
    refine ⟨hl,hr,?_⟩
    by_cases hca : c ∈ A
    · have := (hc' hca).1
      have := hor A ha hca
      have := (mem_Icc.mp hc).1
      exact Or.inl (gap _ (by unfold a; omega))
    · exact Or.inr (hq' hca)
  · rw [mul_comm (L+1) (R+1)]
    apply save_slots ((Nat.sub_le _ _).trans (min_le_right _ _) : h ≤ R) (Or.inr hq) j i
    · intro A ha B hb e
      exact hi ha hb (congrArg Prod.swap e)
    intro A ha
    obtain ⟨hl,hr,hq',hc'⟩ := fit A ha
    refine ⟨hr,hl,?_⟩
    by_cases hca : c ∈ A
    · have := (hc' hca).2
      have := hor A ha hca
      have := (mem_Icc.mp hc).2
      exact Or.inl (gap _ (by unfold a; omega))
    · exact Or.inr (by rw [add_comm]; exact hq' hca)

#print axioms arm_slots
end Erdos272.Nonstarred.Cutoff820.AllOrders
