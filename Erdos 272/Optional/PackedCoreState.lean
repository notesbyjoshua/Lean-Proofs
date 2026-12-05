import ErdosReplay.Checker
import Optional.CoreCapacity

open scoped BigOperators

namespace ErdosReplay
open Erdos272

def stateMasks (p : Array Nat) (b : Bits) : Finset Nat :=
  (decodeMask p.size b).image (fun i => p[i])

def checkCorePool (n : Nat) (covered uncovered present absent : List Nat) (p : Array Nat) : Bool :=
  let table := apLookup n
  (Array.range (2^n)).all fun a =>
    !(decide (2 ≤ setSize n a) &&
      covered.all (fun c => a &&& c == 0 || apFromTable n table (a &&& c)) &&
      uncovered.all (fun c => !(contained c a)) &&
      present.all (fun c => a == c || apFromTable n table (a &&& c)) &&
      !(absent.contains a)) || p.contains a

theorem checkCorePool_sound {n : Nat} {covered uncovered present absent : List Nat} {p : Array Nat}
    (hcheck : checkCorePool n covered uncovered present absent p = true) :
    coreCandidatePool n covered.toFinset uncovered.toFinset present.toFinset absent.toFinset ⊆
      p.toList.toFinset := by
  intro a ha
  obtain ⟨hr, ht, hc, hn, hp, hnot⟩ := Finset.mem_filter.mp ha
  have h := Array.all_eq_true_iff_forall_mem.mp hcheck a (Array.mem_range.mpr (Finset.mem_range.mp hr))
  have htest : (decide (2 ≤ setSize n a) &&
      covered.all (fun c => a &&& c == 0 || apFromTable n (apLookup n) (a &&& c)) &&
      uncovered.all (fun c => !(contained c a)) &&
      present.all (fun c => a == c || apFromTable n (apLookup n) (a &&& c)) &&
      !(absent.contains a)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
      beq_iff_eq, apFromTable_eq, Bool.not_eq_true']
    exact ⟨⟨⟨⟨ht, fun c h => hc c (List.mem_toFinset.mpr h)⟩,
      fun c h => hn c (List.mem_toFinset.mpr h)⟩, fun c h => hp c (List.mem_toFinset.mpr h)⟩,
      Bool.eq_false_iff.mpr (fun h => hnot (List.mem_toFinset.mpr (List.contains_iff_mem.mp h)))⟩
  rw [htest, Bool.not_true, Bool.false_or] at h
  exact List.mem_toFinset.mpr (Array.mem_toList.mpr (Array.contains_iff_mem.mp h))

theorem decodeMask_or (n a b : Nat) :
    decodeMask n (a ||| b) = decodeMask n a ∪ decodeMask n b := by
  ext i
  simp [decodeMask, Nat.testBit_or]

theorem decodeMask_diff (n a b : Nat) :
    decodeMask n (diff a b) = decodeMask n a \ decodeMask n b := by
  ext i
  simp only [decodeMask, Finset.mem_filter, Finset.mem_univ, true_and, diff,
    Nat.testBit_xor, Nat.testBit_and, Finset.mem_sdiff]
  cases a.testBit i.val <;> cases b.testBit i.val <;> decide

theorem decodeMask_add {n : Nat} (b : Bits) (i : Fin n) :
    decodeMask n (add b i.val) = insert i (decodeMask n b) := by
  ext j
  simp only [decodeMask, add, Finset.mem_filter, Finset.mem_univ, true_and,
    Nat.testBit_or, Finset.mem_insert, Bool.or_eq_true]
  have he : (1 <<< i.val) = 2^i.val := by rw [Nat.shiftLeft_eq]; simp
  rw [he, Nat.testBit_two_pow]
  have h (j : Fin n) : (i.val = j.val) ↔ j = i := Fin.ext_iff.symm.trans eq_comm
  rw [decide_eq_true_eq, h, or_comm]

theorem decodeMask_full (n : Nat) : decodeMask n (full n) = Finset.univ := by
  ext i
  rw [show full n = 2^n-1 by simp only [full, Nat.shiftLeft_eq, one_mul]]
  simp only [decodeMask, Finset.mem_filter, Finset.mem_univ, true_and,
    Nat.testBit_two_pow_sub_one, decide_eq_true_eq, i.isLt]

theorem stateMasks_or (p : Array Nat) (a b : Bits) :
    stateMasks p (a ||| b) = stateMasks p a ∪ stateMasks p b := by
  simp [stateMasks, decodeMask_or, Finset.image_union]

theorem stateMasks_and {p : Array Nat} (a b : Bits)
    (hunique : Function.Injective (fun i : Fin p.size => p[i])) :
    stateMasks p (a &&& b) = stateMasks p a ∩ stateMasks p b := by
  unfold stateMasks
  rw [decodeMask_and, Finset.image_inter _ _ hunique]

theorem packed_zero_quota_prune {p : Array Nat} {F : Finset Nat} {s : State} {q : Bits}
    (hunique : Function.Injective (fun i : Fin p.size => p[i]))
    (hV : F \ stateMasks p s.h ⊆ stateMasks p s.v)
    (hquota : (((F \ stateMasks p s.h) \ stateMasks p q).card : Int) ≤ 0) :
    F \ stateMasks p s.h ⊆ stateMasks p (s.v &&& q) := by
  rw [stateMasks_and _ _ hunique]
  exact fun _ ha => Finset.mem_inter.mpr ⟨hV ha, prune_zero_quota hquota ha⟩

theorem packed_size_leaf_bound {p : Array Nat} {R : Finset Nat} {v left : Nat}
    (hsub : R ⊆ stateMasks p v) (hcount : (decodeMask p.size v).card < left) :
    R.card < left :=
  ((Finset.card_le_card hsub).trans Finset.card_image_le).trans_lt hcount

theorem stateMasks_add (p : Array Nat) (b : Bits) (i : Fin p.size) :
    stateMasks p (add b i.val) = insert p[i] (stateMasks p b) := by
  simp [stateMasks, decodeMask_add, Finset.image_insert]

theorem stateMasks_full (p : Array Nat) :
    stateMasks p (full p.size) = Finset.univ.image (fun i : Fin p.size => p[i]) := by
  simp [stateMasks, decodeMask_full]

theorem stateMasks_zero (p : Array Nat) : stateMasks p 0 = ∅ := by
  simp [stateMasks, decodeMask]

theorem stateMasks_full_eq_pool (p : Array Nat) :
    stateMasks p (full p.size) = p.toList.toFinset := by
  ext a
  rw [stateMasks_full, Finset.mem_image, List.mem_toFinset, Array.mem_toList]
  simp only [Finset.mem_univ, true_and, Array.mem_iff_getElem]
  exact ⟨fun ⟨i, h⟩ => ⟨i.val, i.isLt, h⟩, fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩⟩

theorem packed_branch_preserves {n : Nat} {F : Finset Nat} {c : Context} {s : State}
    (k : Fin c.p.size) (hv : Valid n F) (hk : c.p[k] ∈ F)
    (hp : F \ stateMasks c.p s.h ⊆ stateMasks c.p s.v)
    (hgraph : ∀ i : Fin c.p.size, c.p[i] ≠ c.p[k] →
      isAP n (c.p[k] &&& c.p[i]) = true → (c.adj[k.val]!).testBit i.val = true) :
    F \ stateMasks c.p (add s.h k.val) ⊆ stateMasks c.p (s.v &&& c.adj[k.val]!) := by
  intro a ha
  rw [stateMasks_add] at ha
  obtain ⟨haF, hnot⟩ := Finset.mem_sdiff.mp ha
  have hne : a ≠ c.p[k] := fun h => hnot (h ▸ Finset.mem_insert_self _ _)
  have hnot' : a ∉ stateMasks c.p s.h := fun h => hnot (Finset.mem_insert_of_mem h)
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hp (Finset.mem_sdiff.mpr ⟨haF, hnot'⟩))
  apply Finset.mem_image.mpr
  refine ⟨i, ?_, rfl⟩
  rw [decodeMask_and]
  exact Finset.mem_inter.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    hgraph i hne (hv.2 _ hk _ haF hne.symm)⟩⟩

def visitedBits {m : Nat} : List (Fin m) → Bits
  | [] => 0
  | i :: is => add (visitedBits is) i.val

theorem decodeMask_visitedBits {m : Nat} (is : List (Fin m)) :
    decodeMask m (visitedBits is) = is.toFinset := by
  induction is with
  | nil => simp [visitedBits, decodeMask]
  | cons i is ih => simp [visitedBits, decodeMask_add, ih]

/-- For any verified hit set, a family follows the first stored child that
it contains. All prior children can be deleted before intersecting neighbors. -/
theorem packed_first_hit_branch {n : Nat} {F : Finset Nat} {c : Context} {s : State}
    (children : List (Fin c.p.size)) (hv : Valid n F)
    (hpool : F \ stateMasks c.p s.h ⊆ stateMasks c.p s.v)
    (hhit : ∃ i ∈ children, c.p[i] ∈ F \ stateMasks c.p s.h)
    (hgraph : ∀ k i : Fin c.p.size, c.p[i] ≠ c.p[k] →
      isAP n (c.p[k] &&& c.p[i]) = true → (c.adj[k.val]!).testBit i.val = true) :
    ∃ before k after, children = before ++ k :: after ∧ c.p[k] ∈ F \ stateMasks c.p s.h ∧
      F \ stateMasks c.p (add s.h k.val) ⊆
        stateMasks c.p (diff s.v (visitedBits before) &&& c.adj[k.val]!) := by
  let R := (Finset.univ : Finset (Fin c.p.size)).filter
    (fun i => c.p[i] ∈ F \ stateMasks c.p s.h)
  have hR (i : Fin c.p.size) : i ∈ R ↔ c.p[i] ∈ F \ stateMasks c.p s.h := by simp [R]
  obtain ⟨i, hi, hiF⟩ := hhit
  obtain ⟨before, k, after, he, hk, hbefore⟩ :=
    first_hit R children ⟨i, hi, (hR i).mpr hiF⟩
  have hkF := (hR k).mp hk
  let s' : State := ⟨diff s.v (visitedBits before), s.x, s.h⟩
  have hp : F \ stateMasks c.p s'.h ⊆ stateMasks c.p s'.v := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hpool ha)
    apply Finset.mem_image.mpr
    refine ⟨j, ?_, rfl⟩
    change j ∈ decodeMask c.p.size (diff s.v (visitedBits before))
    rw [decodeMask_diff, decodeMask_visitedBits]
    exact Finset.mem_sdiff.mpr ⟨hj, fun h => hbefore j (List.mem_toFinset.mp h) ((hR j).mpr ha)⟩
  exact ⟨before, k, after, he, hkF,
    packed_branch_preserves (s := s') k hv (Finset.mem_sdiff.mp hkF).1 hp (hgraph k)⟩

theorem packed_requirement_leaf {p : Array Nat} {F : Finset Nat} {s : State} {req : Bits}
    (hunique : Function.Injective (fun i : Fin p.size => p[i]))
    (hroot : F ⊆ stateMasks p s.h ∪ stateMasks p s.v)
    (hhit : ∃ i ∈ decodeMask p.size req, p[i] ∈ F)
    (hclosed : req &&& (s.h ||| s.v) = 0) : False := by
  obtain ⟨i, hi, hif⟩ := hhit
  have h := hroot hif
  rw [← stateMasks_or] at h
  obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp h
  have he : j = i := hunique hji
  subst j
  have hz : i ∈ decodeMask p.size (req &&& (s.h ||| s.v)) := by
    rw [decodeMask_and]
    exact Finset.mem_inter.mpr ⟨hi, hj⟩
  simp [hclosed, decodeMask] at hz

theorem packed_requirement_hits {p : Array Nat} {F : Finset Nat} {s : State} {req : Bits}
    (hunique : Function.Injective (fun i : Fin p.size => p[i]))
    (hpool : F \ stateMasks p s.h ⊆ stateMasks p s.v)
    (hhit : ∃ i ∈ decodeMask p.size req, p[i] ∈ F)
    (hs : s.h &&& req = 0) :
    ∃ i ∈ decodeMask p.size (s.v &&& req), p[i] ∈ F \ stateMasks p s.h := by
  obtain ⟨i, hi, hif⟩ := hhit
  have hiR : p[i] ∈ F \ stateMasks p s.h := Finset.mem_sdiff.mpr ⟨hif, fun hh => by
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hh
    have hji : j = i := hunique he
    subst j
    have hz : i ∈ decodeMask p.size (s.h &&& req) := by
      rw [decodeMask_and]
      exact Finset.mem_inter.mpr ⟨hj, hi⟩
    simp [hs, decodeMask] at hz⟩
  obtain ⟨j, hj, he⟩ := Finset.mem_image.mp (hpool hiR)
  have hji : j = i := hunique he
  subst j
  rw [decodeMask_and]
  exact ⟨i, Finset.mem_inter.mpr ⟨hj, hi⟩, hiR⟩

theorem packed_pivot_hits {n : Nat} {F : Finset Nat} {c : Context} {s : State}
    (j : Fin c.p.size) (hv : Valid n F) (hm : MaximalValid n F)
    (hj : 0 < c.p[j] ∧ c.p[j] < 2^n)
    (hpool : F \ stateMasks c.p s.h ⊆ stateMasks c.p s.v)
    (hn : c.p[j] ∉ stateMasks c.p s.h)
    (hc : ∀ a ∈ stateMasks c.p s.h, isAP n (c.p[j] &&& a) = true)
    (hsound : ∀ i : Fin c.p.size, (c.adj[j.val]!).testBit i.val = true →
      c.p[j] ≠ c.p[i] ∧ isAP n (c.p[j] &&& c.p[i]) = true) :
    ∃ i ∈ decodeMask c.p.size (diff s.v c.adj[j.val]!),
      c.p[i] ∈ F \ stateMasks c.p s.h := by
  obtain ⟨a, haV, haF, ha⟩ := pivot_hits_remainder hv hm hj hpool hn hc
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp haV
  refine ⟨i, ?_, haF⟩
  rw [decodeMask_diff]
  refine Finset.mem_sdiff.mpr ⟨hi, fun h => ?_⟩
  have hadj := hsound i (Finset.mem_filter.mp h).2
  rcases ha with he | hbad
  · exact hadj.1 he.symm
  · exact Bool.false_ne_true (hbad.symm.trans hadj.2)

theorem packed_requirement_select {p : Array Nat} {F : Finset Nat} {r : Bits}
    (k : Fin p.size) (honly : decodeMask p.size r = {k})
    (hhit : ∃ i ∈ decodeMask p.size r, p[i] ∈ F) : p[k] ∈ F := by
  obtain ⟨i, hi, hif⟩ := hhit
  rw [honly, Finset.mem_singleton] at hi
  subst i
  exact hif

def colorMask : List Bits → Bits
  | [] => 0
  | c :: cs => c ||| colorMask cs

theorem colorMask_fold (cs : List Bits) (a : Bits) :
    cs.foldl (· ||| ·) a = a ||| colorMask cs := by
  induction cs generalizing a with
  | nil => simp [colorMask]
  | cons c cs ih => simp only [List.foldl_cons, ih, colorMask, Nat.or_assoc]

theorem mem_stateMasks_colorMask {p : Array Nat} {x : Nat} {cs : List Bits} :
    x ∈ stateMasks p (colorMask cs) ↔ ∃ c ∈ cs, x ∈ stateMasks p c := by
  induction cs with
  | nil => simp [colorMask, stateMasks, decodeMask]
  | cons c cs ih =>
    rw [colorMask, stateMasks_or, Finset.mem_union, ih]
    constructor
    · rintro (h | ⟨b, hb, hx⟩)
      · exact ⟨c, List.mem_cons_self .., h⟩
      · exact ⟨b, List.mem_cons_of_mem c hb, hx⟩
    · rintro ⟨b, hb, hx⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl hx
      · exact Or.inr ⟨b, hb, hx⟩

theorem packed_coloring_bound {n : Nat} {F : Finset Nat} {c : Context} {v : Bits}
    (cs : List Bits) (hv : Valid n F) (hsub : F ⊆ stateMasks c.p v)
    (hcover : cs.foldl (· ||| ·) 0 = v)
    (hgraph : ∀ i j : Fin c.p.size, c.p[i] ≠ c.p[j] → isAP n (c.p[i] &&& c.p[j]) = true →
      (c.adj[i.val]!).testBit j.val = true)
    (hcolors : ∀ b ∈ cs, ∀ i ∈ decodeMask c.p.size b, ∀ j ∈ decodeMask c.p.size b, (c.adj[i.val]!).testBit j.val = false) :
    F.card ≤ cs.length := by
  classical
  have hcol (a : F) : ∃ b : cs.toFinset, a.val ∈ stateMasks c.p b.val := by
    have hm := hsub a.property
    rw [← hcover, colorMask_fold, Nat.zero_or] at hm
    obtain ⟨b, hb, ha⟩ := mem_stateMasks_colorMask.mp hm
    exact ⟨⟨b, List.mem_toFinset.mpr hb⟩, ha⟩
  let f : F → cs.toFinset := fun a => Classical.choose (hcol a)
  have hinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    by_contra hne
    have ha := Classical.choose_spec (hcol a)
    have hb : b.val ∈ stateMasks c.p (f b).val := Classical.choose_spec (hcol b)
    rw [← hab] at hb
    obtain ⟨i, hi, hie⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hj, hje⟩ := Finset.mem_image.mp hb
    have hh := hgraph i j (fun h => hne (hie.symm.trans (h.trans hje)))
      (by simpa only [hie, hje] using hv.2 _ a.property _ b.property hne)
    have hbad := hcolors (f a).val (List.mem_toFinset.mp (f a).property) i hi j hj
    rw [hbad] at hh
    contradiction
  have h := Fintype.card_le_of_injective f hinj
  exact (by simpa only [Fintype.card_coe] using h : F.card ≤ cs.toFinset.card).trans (List.toFinset_card_le cs)

theorem packed_weighted_leaf_bound {n left : Nat} {R M : Finset Nat} {c : Context}
    {rem : Bits} (cs : List Bits) (qual : Nat → Bits) (budget : Nat → Nat)
    (hv : Valid n R)
    (hQ : ∀ m ∈ M, (R \ stateMasks c.p (qual m)).card ≤ budget m)
    (hrem : ∀ a ∈ R, (∀ m ∈ M, a ∈ stateMasks c.p (qual m)) → a ∈ stateMasks c.p rem)
    (hcover : cs.foldl (· ||| ·) 0 = rem)
    (hgraph : ∀ i j : Fin c.p.size, c.p[i] ≠ c.p[j] → isAP n (c.p[i] &&& c.p[j]) = true →
      (c.adj[i.val]!).testBit j.val = true)
    (hcolors : ∀ b ∈ cs, ∀ i ∈ decodeMask c.p.size b, ∀ j ∈ decodeMask c.p.size b,
      (c.adj[i.val]!).testBit j.val = false)
    (hclosed : cs.length + ∑ m ∈ M, budget m < left) : R.card < left := by
  let G := R.filter fun a => ∀ m ∈ M, a ∈ stateMasks c.p (qual m)
  have hG : G ⊆ stateMasks c.p rem := by
    intro a ha
    obtain ⟨haR, haQ⟩ := Finset.mem_filter.mp ha
    exact hrem a haR haQ
  have hsize := packed_coloring_bound (F := G) cs
    (validSubset hv (Finset.filter_subset ..)) hG hcover hgraph hcolors
  have hR := remainder_card_le_weighted_quotas R M (fun m => stateMasks c.p (qual m)) budget hQ
  exact (hR.trans (Nat.add_le_add_right hsize _)).trans_lt hclosed

end ErdosReplay
