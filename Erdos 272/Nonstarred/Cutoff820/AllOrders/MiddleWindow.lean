import Nonstarred.Cutoff820.AllOrders.FirstEstimate

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset Primitive
open scoped Classical

/-- Simultaneous numerical obstruction. All available pitch prices use
the same parameters. No family or external certificate occurs here. -/
def MiddlePossible (n c Z s : ℕ) (odd : Bool) : Prop :=
  let N := n-1
  (↑(n.choose 2+1 : ℕ):ℝ) < 329/200*(pivotProduct n c Z:ℝ) + N + 8/819*(N:ℝ)^2 +
      jointArea n c Z s odd + ((s:ℝ)*N - (s:ℝ)^2/2) + 3*N ∧
  ∀ t K, pitchAvailable N Z t K →
    (↑(1600*(c-1) + 8*t*(N-s)^2 +
      (if odd then (100-2*t)*(2*N^2) else 0) : ℕ) : ℝ) <
      ↑(1600*(3*n-5) + 16*K*N + 16*t*(3*N/4) + 4*t*(2*N+loss4 n c Z s) +
      (if odd then (100-2*t)*((n-c)^2+16*N) else 0) : ℕ) +
      1600*Zstock n c Z s odd

variable {n c Z s : ℕ} {F : Finset (Finset ℕ)} {W : Finset ℕ}

theorem simultaneous_estimates (hn : 820 ≤ n) (hF : Admissible n F)
    (hp : Pivot F (c+Z)) (hz : c+Z ≤ n) (hc : c ∈ Icc 1 n)
    (hd : n-1 < (shortRows F).card) (hw : W ∈ F) (ho : c ∉ W)
    (hmin : ∀ A ∈ F, c ∉ A → s ≤ A.card) (hsize : W.card = s)
    (hs : 6 < s) (hbig : n.choose 2 + 1 < F.card) :
    ∃ odd, MiddlePossible n c Z s odd := by
  subst s
  have hcore : c ∈ shortCore n F 3 := by
    refine mem_shortCore.mpr ⟨hc,fun A ha hl => ?_⟩
    by_contra he
    have := hmin A ha he
    omega
  let odd := decide (∃ T ∈ F, ∀ x ∈ T, ¬ 2 ∣ gapSize c x)
  have he : odd = true ↔ ∃ T ∈ F, ∀ x ∈ T, ¬ 2 ∣ gapSize c x := decide_eq_true_iff
  have hb : (↑(n.choose 2+1 : ℕ):ℝ) < F.card := by exact_mod_cast hbig
  refine ⟨odd,hb.trans_le (first_estimate hn hF hp hz hcore hd hw ho hmin he.mpr),?_⟩
  intro t K ha
  have h := second_estimate hn hF hp hz hcore hd hw ho hmin he ha
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at h hb ⊢
  linarith only [h,hb]

theorem dense_middle_obstruction (hn : 820 ≤ n) (hF : Admissible n F)
    (hbig : n.choose 2 + 1 < F.card) (hd : n-1 < (shortRows F).card) :
    ∃ c Z s odd, c ∈ Icc 1 n ∧ c+Z ≤ n ∧ 17*(n-1) < 200*s ∧
      25*s < 7*(n-1) ∧ MiddlePossible n c Z s odd := by
  obtain ⟨_,s,c,_,_,hs,_,_,_,_,hc,⟨W,hw,hom,hsize⟩,_,_,hl,hu⟩ :=
    dense_seven_twenty_fifths hn hF hbig hd
  obtain ⟨hc',hm⟩ := mem_shortCore.mp hc
  have hmin (A) (ha : A ∈ F) (he : c ∉ A) : s ≤ A.card := by
    have h := mt (hm A ha) he
    omega
  obtain ⟨v,hv,hp⟩ := span_pivot hF
  rcases le_total c v with h|h
  · obtain ⟨Z,rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨odd,hodd⟩ := simultaneous_estimates hn hF hp (mem_Icc.mp hv).2 hc' hd
      hw hom hmin hsize hs hbig
    exact ⟨c,Z,s,odd,hc',(mem_Icc.mp hv).2,hl,hu,hodd⟩
  let G := F.image (reflectMember n)
  have ground {A} (ha : A ∈ F) : A ⊆ Icc 1 n := fun _ hx => mem_Icc.mpr (hF.1.1.1 A ha _ hx)
  have inj : Set.InjOn (reflectMember n) (↑F : Set (Finset ℕ)) := by
    intro A ha B hb eq
    have he := congrArg (reflectMember n) eq
    rwa [reflected_member_involutive (ground ha),reflected_member_involutive (ground hb)] at he
  have hg : G.card = F.card := card_image_of_injOn inj
  have hshort : (shortRows F).card ≤ (shortRows G).card := by
    apply card_le_card_of_injOn (reflectMember n)
    · intro A ha
      obtain ⟨ha,hl⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_image.mpr ⟨A,ha,rfl⟩,
        (reflect_card_on_ground (ground ha)).trans_le hl⟩
    · exact inj.mono (show (↑(shortRows F) : Set (Finset ℕ)) ⊆ ↑F from
        fun _ h => (mem_filter.mp h).1)
  have hmin' (A) (ha : A ∈ G) (he : reflectPoint n c ∉ A) : s ≤ A.card := by
    obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
    rw [reflect_card_on_ground (ground hb)]
    exact hmin _ hb (fun h' => he (mem_image.mpr ⟨c,h',rfl⟩))
  have hp' : Pivot G (reflectPoint n c + (c-v)) := by
    intro A ha
    obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
    obtain ⟨x,hx,y,hy,hx',hy'⟩ := hp B hb
    have := (mem_Icc.mp hc').2
    refine ⟨_,mem_image.mpr ⟨y,hy,rfl⟩,_,mem_image.mpr ⟨x,hx,rfl⟩,?_⟩
    unfold reflectPoint
    omega
  have hz : reflectPoint n c + (c-v) ≤ n := by
    have := mem_Icc.mp hv
    have := mem_Icc.mp hc'
    unfold reflectPoint
    omega
  obtain ⟨odd,hodd⟩ := simultaneous_estimates hn (reflected_admissible hF) hp' hz
    (reflect_ground hc') (hd.trans_le hshort) (mem_image.mpr ⟨W,hw,rfl⟩)
    (mt (reflect_mem_iff_ground (ground hw) hc').mp hom) hmin'
    ((reflect_card_on_ground (ground hw)).trans hsize) hs (by rw [hg]; exact hbig)
  exact ⟨_,_,s,odd,reflect_ground hc',hz,hl,hu,hodd⟩

#print axioms simultaneous_estimates
#print axioms dense_middle_obstruction
end Erdos272.Nonstarred.Cutoff820.AllOrders
