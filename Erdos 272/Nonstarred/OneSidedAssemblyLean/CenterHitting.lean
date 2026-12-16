import Nonstarred.OneSidedAssemblyLean.ExceptionCatalogue

namespace Erdos272.Nonstarred

open Finset

theorem center_hitting_bound_for_small_members {n c t : ℕ}
    {F S : Finset (Finset ℕ)} {B : Finset ℕ} (ht : 120 ≤ t)
    (hF : Admissible n F) (hc : c ∈ Icc 1 n) (hB : B ∈ F) (hBc : c ∉ B)
    (hS : S ⊆ rootedMembers (crookedMembers F) c)
    (hsmall : ∀ A ∈ S, A.card ≤ t) :
    (S.card : ℝ) ≤ n*(B.card+((82/100+(4/15)*Real.log t)^2/2+2*Real.log n)) := by
  classical
  obtain ⟨E,_,hE,hits⟩ := bounded_hitting_exceptions_for_small_members ht hF hc hB hBc hS hsmall
  obtain ⟨Z,hZS,hbad,pair,hpair,hinj⟩ := subfamily_rooted_hitting_catalogue hF hBc hS
    ⟨E,le_rfl,hits⟩
  have hex A : ∃ b x : ℕ, A ∈ Z → b ∈ B ∧ x ∈ Icc 1 n ∧ pair A = {b,x} := by
    by_cases hA : A ∈ Z
    · obtain ⟨hp,hh,_⟩ := hpair A hA
      obtain ⟨b,hb⟩ := hh
      obtain ⟨hbP,hbB⟩ := mem_inter.mp hb
      obtain ⟨hG,hcard⟩ := mem_powersetCard.mp hp
      obtain ⟨u,v,_,hpair⟩ := card_eq_two.mp hcard
      have hb' := hbP
      rw [hpair,mem_insert,mem_singleton] at hb'
      rcases hb' with he | he
      · subst b
        exact ⟨u,v,fun _ => ⟨hbB,(mem_erase.mp (hG (show v ∈ pair A by rw [hpair]; simp))).2,hpair⟩⟩
      · subst b
        exact ⟨v,u,fun _ => ⟨hbB,(mem_erase.mp (hG (show u ∈ pair A by rw [hpair]; simp))).2,
          hpair.trans (pair_comm _ _)⟩⟩
    · exact ⟨0,0,fun h => (hA h).elim⟩
  choose b x hp using hex
  have hgood : Z.card ≤ B.card*n := by
    have hh : Z.card ≤ (B ×ˢ Icc 1 n).card := by
      apply card_le_card_of_injOn (fun A => (b A,x A))
      · intro A hA
        exact mem_product.mpr ⟨(hp A hA).1,(hp A hA).2.1⟩
      · intro A hA D hD he
        apply hinj hA hD
        have hbe := congrArg Prod.fst he
        have hxe := congrArg Prod.snd he
        change b A = b D at hbe
        change x A = x D at hxe
        rw [(hp A hA).2.2,(hp D hD).2.2,hbe,hxe]
    rwa [card_product,Nat.card_Icc,Nat.add_sub_cancel] at hh
  have htotal : S.card ≤ B.card*n+E.card := by
    rw [← card_sdiff_add_card_eq_card hZS]
    exact Nat.add_le_add hbad hgood |>.trans_eq (Nat.add_comm _ _)
  have hreal : (S.card : ℝ) ≤ (B.card : ℝ)*n+E.card := by exact_mod_cast htotal
  nlinarith only [hreal,hE]

theorem actual_center_hitting_bound {n c : ℕ} {F : Finset (Finset ℕ)} {B : Finset ℕ}
    (hn : 120 ≤ n) (hF : Admissible n F) (hc : c ∈ Icc 1 n) (hB : B ∈ F) (hBc : c ∉ B) :
    ((rootedMembers (crookedMembers F) c).card : ℝ) ≤ n*(B.card+tailExceptions (Real.log n)) := by
  classical
  apply center_hitting_bound_for_small_members hn hF hc hB hBc (fun _ h => h)
  intro A hA
  have hAF := (mem_filter.mp (mem_filter.mp hA).1).1
  have hsub : A ⊆ Icc 1 n := fun x hx => mem_Icc.mpr (hF.1.1.1 A hAF x hx)
  simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card hsub

#print axioms center_hitting_bound_for_small_members
#print axioms actual_center_hitting_bound

end Erdos272.Nonstarred
