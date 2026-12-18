import Nonstarred.Cutoff820.Coverage
import Nonstarred.Cutoff820.GenuineStock
import Nonstarred.Cutoff820.ShortCore820.ArithmeticCertificateCore
import Nonstarred.Cutoff820.ShortCore820.FiniteCount
import Nonstarred.Cutoff820.CrossContactGeometry.IntervalStock
import Mathlib.Data.Nat.Sqrt

namespace Erdos272.Nonstarred.Cutoff820

open Finset

/-- Below the square root there are few denominators. Above it there are few
distinct quotients, each on one interval of denominators. -/
private theorem sum_quotients_split {N a b : ℕ} (ha : a ≤ N.sqrt)
    (hb : N.sqrt ≤ b) (hbN : b ≤ N) (f : ℕ → ℕ) :
    (∑ d ∈ Icc a b, f (N/d)) =
      (∑ d ∈ Icc a N.sqrt, f (N/d)) +
      ∑ q ∈ Icc 1 N.sqrt, (min b (N/q)-max N.sqrt (N/(q+1)))*f q := by
  let m := N.sqrt
  let T := Ioc m b
  have hdis : Disjoint (Icc a m) T := by
    rw [disjoint_left]
    exact fun _ hx hy => (not_lt_of_ge (mem_Icc.mp hx).2) (mem_Ioc.mp hy).1
  have hu : Icc a b = Icc a m ∪ T := by
    ext d
    simp only [mem_Icc,mem_Ioc,mem_union,T]
    constructor <;> omega
  have hlabel d (hd : d ∈ T) : N/d ∈ Icc 1 m := by
    obtain ⟨hmd,hdb⟩ := mem_Ioc.mp hd
    have hd0 : 0 < d := by omega
    refine mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hd0).mpr (by simpa using hdb.trans hbN),?_⟩
    by_contra! h
    have hprod := (Nat.le_div_iff_mul_le hd0).mp (show m+1 ≤ N/d by omega)
    have hm := Nat.mul_le_mul_left (m+1) (show m+1 ≤ d by omega)
    exact (not_le_of_gt (Nat.lt_succ_sqrt N)) (hm.trans hprod)
  have hfiber q (hq : q ∈ Icc 1 m) :
      T.filter (fun d => N/d=q) = Ioc (max m (N/(q+1))) (min b (N/q)) := by
    have hq0 : 0 < q := (mem_Icc.mp hq).1
    ext d
    constructor
    · intro hd
      obtain ⟨hd,he⟩ := mem_filter.mp hd
      obtain ⟨hmd,hdb⟩ := mem_Ioc.mp hd
      have hd0 : 0 < d := by omega
      have hdq : d ≤ N/q := (Nat.le_div_iff_mul_le hq0).mpr (by
        rw [Nat.mul_comm]
        exact (Nat.le_div_iff_mul_le hd0).mp he.ge)
      have hqd := (Nat.div_lt_iff_lt_mul (by omega : 0 < q+1)).mpr (by
        rw [Nat.mul_comm]
        exact (Nat.div_lt_iff_lt_mul hd0).mp (by omega : N/d < q+1))
      exact mem_Ioc.mpr ⟨max_lt hmd hqd,le_min hdb hdq⟩
    · intro hd
      obtain ⟨hl,hr⟩ := mem_Ioc.mp hd
      have hmd := (le_max_left _ _).trans_lt hl
      have hd0 : 0 < d := by omega
      have hqle : q ≤ N/d := (Nat.le_div_iff_mul_le hd0).mpr (by
        rw [Nat.mul_comm]
        exact (Nat.le_div_iff_mul_le hq0).mp (hr.trans (min_le_right _ _)))
      have hqlt := (Nat.div_lt_iff_lt_mul hd0).mpr (by
        rw [Nat.mul_comm]
        exact (Nat.div_lt_iff_lt_mul (by omega : 0 < q+1)).mp ((le_max_right _ _).trans_lt hl))
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hmd,hr.trans (min_le_left _ _)⟩,by omega⟩
  rw [hu,sum_union hdis,← sum_fiberwise_of_maps_to hlabel (fun d => f (N/d))]
  congr 1
  apply sum_congr rfl
  intro q hq
  calc
    _ = ∑ _ ∈ T.filter (fun d => N/d=q), f q := by
      apply sum_congr rfl
      intro d hd
      rw [(mem_filter.mp hd).2]
    _ = _ := by
      simp only [sum_const,nsmul_eq_mul,hfiber q hq,Nat.card_Ioc,Nat.cast_id,m]

theorem genuine_stock_quotient_eval {n : ℕ} (hn : 820 ≤ n) :
    genuineStock n =
      (∑ d ∈ Icc 1 (n-1).sqrt, (((n-1)/d+2)^2/4-3)) +
      ∑ q ∈ Icc 1 (n-1).sqrt,
        (min ((n-1)/2) ((n-1)/q)-max (n-1).sqrt ((n-1)/(q+1)))*((q+2)^2/4-3) := by
  have hm : 2 ≤ (n-1).sqrt := Nat.le_sqrt.mpr (by omega)
  have hs := Nat.sqrt_le (n-1)
  have hh := Nat.mul_le_mul_right (n-1).sqrt hm
  unfold genuineStock
  exact sum_quotients_split (by omega) (by omega) (by omega) (fun k => (k+2)^2/4-3)

theorem reduced_exception_quotient_eval {n : ℕ} (hn : 820 ≤ n) :
    reducedExceptionBound n =
      2 * ((∑ d ∈ Icc 2 (n-1).sqrt, (n-1)/d) +
        ∑ q ∈ Icc 1 (n-1).sqrt,
          (min (n-1) ((n-1)/q)-max (n-1).sqrt ((n-1)/(q+1)))*q) + 17*(n-1)/10 := by
  have hm : 2 ≤ (n-1).sqrt := Nat.le_sqrt.mpr (by omega)
  have ht := Nat.sqrt_le_self (n-1)
  have hf : (∑ d ∈ Icc 2 n, (n-1)/d) = ∑ d ∈ Icc 2 (n-1), (n-1)/d := by
    have he : Icc 2 n = insert n (Icc 2 (n-1)) := by
      ext d
      simp only [mem_Icc,mem_insert]
      omega
    rw [he,sum_insert (by simp only [mem_Icc]; omega),Nat.div_eq_of_lt (by omega : n-1<n),zero_add]
  have h := sum_quotients_split hm ht le_rfl id
  simp only [id_eq] at h
  rw [reducedExceptionBound,hf,h]

#print axioms genuine_stock_quotient_eval
#print axioms reduced_exception_quotient_eval

end Erdos272.Nonstarred.Cutoff820

namespace Erdos272.Nonstarred.Cutoff820

open Finset

def sqrtOmitterCap (n : ℕ) : ℕ := Nat.sqrt (729*n/400)

def shortCoreScalar (n t : ℕ) : ℕ :=
  genuineStock n+(sqrtOmitterCap n+3*t-2)*n+t*reducedExceptionBound n

private theorem short_core_scalar_mono {a b t : ℕ} (hab : a ≤ b) :
    shortCoreScalar a t ≤ shortCoreScalar b t := by
  have hN := Nat.sub_le_sub_right hab 1
  have hIc (k u v : ℕ) (h : u ≤ v) : Icc k u ⊆ Icc k v :=
    fun _ hx => mem_Icc.mpr ⟨(mem_Icc.mp hx).1,(mem_Icc.mp hx).2.trans h⟩
  have hg : genuineStock a ≤ genuineStock b := by
    unfold genuineStock
    refine (sum_le_sum (g := fun d => (((b-1)/d+2)^2/4-3)) ?_).trans
      (sum_le_sum_of_subset_of_nonneg (hIc _ _ _ (Nat.div_le_div_right hN))
        (fun _ _ _ => Nat.zero_le _))
    intro d _
    exact Nat.sub_le_sub_right (Nat.div_le_div_right
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.div_le_div_right hN) 2) 2)) 3
  have he : reducedExceptionBound a ≤ reducedExceptionBound b := by
    unfold reducedExceptionBound
    apply Nat.add_le_add
    · apply Nat.mul_le_mul_left
      exact (sum_le_sum (fun _ _ => Nat.div_le_div_right hN)).trans
        (sum_le_sum_of_subset_of_nonneg (hIc _ _ _ hab) (fun _ _ _ => Nat.zero_le _))
    · exact Nat.div_le_div_right (Nat.mul_le_mul_left 17 hN)
  have hs : sqrtOmitterCap a ≤ sqrtOmitterCap b :=
    Nat.sqrt_le_sqrt (Nat.div_le_div_right (Nat.mul_le_mul_left 729 hab))
  unfold shortCoreScalar
  exact Nat.add_le_add (Nat.add_le_add hg (Nat.mul_le_mul
    (Nat.sub_le_sub_right (Nat.add_le_add_right hs _) _) hab)) (Nat.mul_le_mul_left _ he)

private theorem genuine_matches_arithmetic {n : ℕ} (hn : 820 ≤ n) :
    genuineStock n = WindowArithmetic.genuine n := by
  rw [genuine_stock_quotient_eval hn]
  simp only [WindowArithmetic.genuine,WindowArithmetic.quotientSum,
    WindowCertificate.quotientSum,finite_sum_icc_as_list,Nat.add_sub_cancel]

private theorem exceptions_match_arithmetic {n : ℕ} (hn : 820 ≤ n) :
    reducedExceptionBound n = WindowArithmetic.exceptions n := by
  rw [reduced_exception_quotient_eval hn]
  simp only [WindowArithmetic.exceptions,WindowArithmetic.quotientSum,
    WindowCertificate.quotientSum,finite_sum_icc_as_list,Nat.add_sub_cancel,id_eq]

theorem short_core_scalar_from_groups {groups : List (ℕ × ℕ)} {lo hi n t lossDiv : ℕ}
    (hgroup : consecutiveIntervals lo hi groups = true)
    (hcheck : groups.all (fun g => Nat.ble (WindowArithmetic.total g.2 t)
      (g.1*(g.1-1)/2+1+g.1^2/lossDiv)) = true)
    (hn : 820 ≤ n) (hl : lo ≤ n) (hh : n < hi) :
    shortCoreScalar n t ≤ n.choose 2+1+n^2/lossDiv := by
  obtain ⟨g,hg,ha,hb⟩ := consecutiveIntervals_sound hgroup hl hh
  have hk := List.all_eq_true.mp hcheck g hg
  have hk' := Nat.le_of_ble_eq_true hk
  have he : shortCoreScalar g.2 t = WindowArithmetic.total g.2 t := by
    simp only [shortCoreScalar,WindowArithmetic.total,genuine_matches_arithmetic (hn.trans hb),
      exceptions_match_arithmetic (hn.trans hb),sqrtOmitterCap,WindowArithmetic.omitterCap]
  rw [← he] at hk'
  rw [Nat.choose_two_right]
  exact (short_core_scalar_mono hb).trans (hk'.trans
    (Nat.add_le_add (Nat.add_le_add_right (Nat.div_le_div_right
      (Nat.mul_le_mul ha (Nat.sub_le_sub_right ha 1))) _) (Nat.div_le_div_right
        (Nat.pow_le_pow_left ha 2))))

theorem singleton_short_core_window_count {n c t loss : ℕ}
    {F : Finset (Finset ℕ)} {W B : Finset ℕ} (hn : n < 1350)
    (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (ht : t = 2 ∨ t = 3) (hWF : W ∈ F) (hW : W.card ≤ t) (hcW : c ∈ W)
    (hshort : ∀ x ∈ W.erase c, ∃ D ∈ F, D.card ≤ 3 ∧ c ∈ D ∧ x ∉ D)
    (hBF : B ∈ F) (hcB : c ∉ B) (hB : 400*B.card^2 ≤ 729*n)
    (hstock : ∀ S ⊆ F, (∀ A ∈ S, 3 ≤ A.card ∧ NonemptyAP A) →
      S.card+loss ≤ genuineStock n) :
    F.card+loss ≤ shortCoreScalar n t := by
  have hcap : B.card ≤ sqrtOmitterCap n := Nat.le_sqrt'.mpr
    ((Nat.le_div_iff_mul_le (by decide : 0 < 400)).mpr (by simpa only [Nat.mul_comm 400] using hB))
  have h := singleton_short_core_finite_count hn hF hc ht hWF hW hcW hshort hBF hcB hstock
  unfold shortCoreScalar
  exact h.trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right n
    (Nat.sub_le_sub_right (Nat.add_le_add_right hcap _) _)) _) _)

def rootedPairScalar (n : ℕ) : ℕ :=
  genuineStock n+(sqrtOmitterCap n+4)*n+3*reducedExceptionBound n+sqrtOmitterCap n

theorem rooted_pair_scalar_mono {a b : ℕ} (hab : a ≤ b) :
    rootedPairScalar a ≤ rootedPairScalar b := by
  have hN := Nat.sub_le_sub_right hab 1
  have hIc (k u v : ℕ) (h : u ≤ v) : Icc k u ⊆ Icc k v :=
    fun _ hx => mem_Icc.mpr ⟨(mem_Icc.mp hx).1,(mem_Icc.mp hx).2.trans h⟩
  have hg : genuineStock a ≤ genuineStock b := by
    unfold genuineStock
    refine (sum_le_sum (g := fun d => (((b-1)/d+2)^2/4-3)) ?_).trans
      (sum_le_sum_of_subset_of_nonneg (hIc _ _ _ (Nat.div_le_div_right hN))
        (fun _ _ _ => Nat.zero_le _))
    intro d _
    exact Nat.sub_le_sub_right (Nat.div_le_div_right
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.div_le_div_right hN) 2) 2)) 3
  have he : reducedExceptionBound a ≤ reducedExceptionBound b := by
    unfold reducedExceptionBound
    apply Nat.add_le_add
    · apply Nat.mul_le_mul_left
      exact (sum_le_sum (fun _ _ => Nat.div_le_div_right hN)).trans
        (sum_le_sum_of_subset_of_nonneg (hIc _ _ _ hab) (fun _ _ _ => Nat.zero_le _))
    · exact Nat.div_le_div_right (Nat.mul_le_mul_left 17 hN)
  have hs : sqrtOmitterCap a ≤ sqrtOmitterCap b :=
    Nat.sqrt_le_sqrt (Nat.div_le_div_right (Nat.mul_le_mul_left 729 hab))
  unfold rootedPairScalar
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hg
    (Nat.mul_le_mul (Nat.add_le_add_right hs 4) hab)) (Nat.mul_le_mul_left 3 he)) hs

/-- A pair through the core has exactly one other site, and that site must belong to the central omitter. -/
theorem rooted_pairs_paid_by_omitter {n c : ℕ} {F S : Finset (Finset ℕ)}
    {B : Finset ℕ} (hF : Admissible n F) (hSF : S ⊆ F) (hB : B ∈ F) (hcB : c ∉ B)
    (hS : ∀ A ∈ S, c ∈ A ∧ A.card = 2) :
    S.card ≤ B.card := by
  classical
  have hcount : S.card ≤ (B.powersetCard 1).card := by
    apply card_le_card_of_injOn (fun A => A.erase c)
    · intro A hA
      obtain ⟨hc,hA₂⟩ := hS A hA
      have hcard : (A.erase c).card = 1 := by rw [card_erase_of_mem hc,hA₂]
      obtain ⟨x,hx⟩ := card_eq_one.mp hcard
      have hAB : A ≠ B := fun he => hcB (he ▸ hc)
      have hmeet := nonempty_iff_ne_empty.mpr
        (nonemptyAP_ne_empty (hF.1.1.2 A (hSF hA) B hB hAB))
      obtain ⟨z,hz⟩ := hmeet
      obtain ⟨hzA,hzB⟩ := mem_inter.mp hz
      have hxz : z = x := mem_singleton.mp (hx ▸ mem_erase.mpr
        ⟨fun he => hcB (he ▸ hzB),hzA⟩)
      rw [hx]
      exact mem_powersetCard.mpr ⟨by simpa [hxz] using hzB,by simp⟩
    · intro A hA D hD he
      change A.erase c = D.erase c at he
      exact (insert_erase (hS A hA).1).symm.trans
        ((congrArg (insert c) he).trans (insert_erase (hS D hD).1))
  simpa only [card_powersetCard,Nat.choose_one_right] using hcount

/-- Every rooted two-site row pays for itself at one site of the central omitter. -/
theorem singleton_short_core_rooted_pairs_count_with_loss {n c loss : ℕ}
    {F : Finset (Finset ℕ)} {W B : Finset ℕ} (hn' : n < 1350)
    (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hWF : W ∈ F) (hW : W.card ≤ 3) (hcW : c ∈ W)
    (hshort : ∀ x ∈ W.erase c, ∃ D ∈ F, D.card ≤ 3 ∧ c ∈ D ∧ x ∉ D)
    (hpair : ∀ A ∈ F, A.card = 2 → c ∈ A)
    (hBF : B ∈ F) (hcB : c ∉ B) (hB : 400*B.card^2 ≤ 729*n)
    (hstock : ∀ S ⊆ F, (∀ A ∈ S, 3 ≤ A.card ∧ NonemptyAP A) →
      S.card+loss ≤ genuineStock n) :
    F.card+loss ≤ rootedPairScalar n := by
  classical
  let K := crookedMembers F
  let P := (F \ K).filter (fun A => 3 ≤ A.card)
  let J := (F \ K).filter (fun A => ¬ 3 ≤ A.card)
  have hP := hstock P ((filter_subset _ _).trans sdiff_subset)
    (fun A hA => ⟨(mem_filter.mp hA).2,Classical.byContradiction (fun he =>
      (mem_sdiff.mp (mem_filter.mp hA).1).2
        (mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hA).1).1,he⟩))⟩)
  have hJF : J ⊆ F := (filter_subset _ _).trans sdiff_subset
  have hJ := rooted_pairs_paid_by_omitter hF hJF hBF hcB (by
    intro A hA
    have h := rooted_card_ge_two hF (hJF hA)
    have hcontra := (mem_filter.mp hA).2
    have he : A.card = 2 := by omega
    exact ⟨hpair A (hJF hA) he,he⟩)
  have hsplit₁ : P.card+J.card = (F \ K).card :=
    filter_card_add_filter_neg_card_eq_card _
  have hsplit₂ : (F \ K).card+K.card=F.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  let E := reducedExceptionBound n
  have hslots x (hx : x ∈ Icc 1 n) :
      ((exceptionSlots n x n).card : ℝ) ≤ (E : ℝ) := by
    exact_mod_cast (exception_slots_floor_bound hx).trans
      (floor_exception_le_reduced (show n ≤ 1349 by omega))
  have hk := singleton_short_core_crooked_count hF hc hWF hshort hBF hcB hslots
  have hk' : K.card ≤ B.card*n+(W.erase c).card*(2*n+E)+E := by exact_mod_cast hk
  have hleaf : (W.erase c).card ≤ 2 := by rw [card_erase_of_mem hcW]; omega
  have hcap : B.card ≤ sqrtOmitterCap n := Nat.le_sqrt'.mpr
    ((Nat.le_div_iff_mul_le (by decide : 0 < 400)).mpr (by simpa only [Nat.mul_comm 400] using hB))
  have hKN := hk'.trans (Nat.add_le_add_right
    (Nat.add_le_add (Nat.mul_le_mul_right n hcap) (Nat.mul_le_mul_right (2*n+E) hleaf)) E)
  have h : F.card+loss ≤ genuineStock n+(sqrtOmitterCap n*n+2*(2*n+E)+E)+sqrtOmitterCap n := by
    omega
  exact h.trans_eq (by dsimp [rootedPairScalar,E]; ring)

theorem singleton_short_core_rooted_pairs_count {n c : ℕ}
    {F : Finset (Finset ℕ)} {W B : Finset ℕ} (hn : n < 1350)
    (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hWF : W ∈ F) (hW : W.card ≤ 3) (hcW : c ∈ W)
    (hshort : ∀ x ∈ W.erase c, ∃ D ∈ F, D.card ≤ 3 ∧ c ∈ D ∧ x ∉ D)
    (hpair : ∀ A ∈ F, A.card = 2 → c ∈ A)
    (hBF : B ∈ F) (hcB : c ∉ B) (hB : 400*B.card^2 ≤ 729*n) :
    F.card ≤ rootedPairScalar n := by
  simpa only [Nat.add_zero] using singleton_short_core_rooted_pairs_count_with_loss
    (loss := 0) hn hF hc hWF hW hcW hshort hpair hBF hcB hB
    (fun S hSF hS => by simpa only [Nat.add_zero] using genuine_ap_stock_bound hF hSF hS)

#print axioms short_core_scalar_from_groups
#print axioms singleton_short_core_rooted_pairs_count_with_loss
#print axioms singleton_short_core_rooted_pairs_count

end Erdos272.Nonstarred.Cutoff820
