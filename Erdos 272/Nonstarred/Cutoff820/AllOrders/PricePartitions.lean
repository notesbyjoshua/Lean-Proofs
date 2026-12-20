import Nonstarred.Cutoff820.AllOrders.FamilyPrices
import Nonstarred.Cutoff820.AllOrders.SieveCover
import Nonstarred.Cutoff820.AllOrders.Contacts

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

def rowFloor (a k : ℕ) :=
  max ((a-1)*(a-k)-(a-2)) ((a-k)*sieveUnit k)

/-- Greatest simultaneous lower price, capped at the entire triple stock. -/
noncomputable def priceTable (n b i : ℕ) :=
  ((range (n.choose 3+1)).filter fun v =>
    ∀ a k : ℕ, b ≤ a → a ≤ n → 2 ≤ k → k+i ≤ a → v ≤ rowFloor a k).sup id

theorem table_mono (n b : ℕ) : Monotone (priceTable n b) := by
  intro i j hij
  apply Finset.sup_mono
  intro v hv
  obtain ⟨hr,hv⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hr,fun a k ha hn hk hj => hv a k ha hn hk (by omega)⟩

theorem table_row {n b : ℕ} {A : Finset ℕ} (hb : 2 ≤ b) (hs : b ≤ A.card)
    (hn : A.card ≤ n) (ha : ¬NonemptyAP A) (j : ℕ) :
    1 ≤ deficit A ∧ priceTable n b (min (deficit A) j) ≤ (intrinsic A).card := by
  have hd := (fee_lower ha hb hs j).1
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < A.card by omega)
  have hp : ({x,y} : Finset ℕ) ⊆ A := insert_subset hx (singleton_subset_iff.mpr hy)
  have hk : 2 ≤ longest A := by
    rw [← card_pair hxy]
    exact le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hp,
      nonemptyAP_of_card_le_two ⟨x,by simp⟩ (card_pair hxy).le⟩)
  have hprice : rowFloor A.card (longest A) ≤ (intrinsic A).card := by
    have := consecutive_price A
    exact max_le (by omega) (sieve_price A)
  refine ⟨hd,?_⟩
  apply Finset.sup_le_iff.mpr
  intro v hv
  unfold deficit at *
  exact ((mem_filter.mp hv).2 _ _ hs hn hk (by omega)).trans hprice

variable {n b : ℕ} {F : Finset (Finset ℕ)}

noncomputable def lowCount (F E : Finset (Finset ℕ)) (i : ℕ) :=
  ((crookedMembers F \ E).filter (fun A => deficit A ≤ i)).card

noncomputable def priceBudget (n b j e : ℕ) (F E : Finset (Finset ℕ)) :=
  (n.choose 3 - ((occupied n F).card + (n-1)^2/4)) + priceTable n b j * e +
    ∑ i ∈ Ico 1 j, (priceTable n b (i+1)-priceTable n b i)*lowCount F E i

theorem priced_partition (hF : Admissible n F) (hb : 2 ≤ b)
    {E : Finset (Finset ℕ)} {e : ℕ} (he : E.card ≤ e)
    (hsize : ∀ A ∈ crookedMembers F, A ∉ E → b ≤ A.card) (j : ℕ) :
    priceTable n b j * (crookedMembers F).card ≤ priceBudget n b j e F E := by
  have h := family_stock hF (show crookedMembers F ⊆ F from filter_subset _ _)
  refine clipped_count (crookedMembers F) E deficit (fun A => (intrinsic A).card)
    (priceTable n b) (lowCount F E) 0 j _ e (table_mono n b) he
    (by change (∑ A ∈ crookedMembers F, (intrinsic A).card) ≤ _; omega)
    (fun _ _ _ => Nat.zero_le _) ?_ (fun _ _ => le_rfl)
  intro A ha hex
  have hle := card_le_card (on_board hF (Subset.refl (crookedMembers F)) A ha)
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hle
  exact table_row hb (hsize A ha hex) hle (mem_filter.mp ha).2 j

theorem pair_partition (hF : Admissible n F) (hb : 2 ≤ b) {x y : ℕ} (hxy : x ≠ y)
    (hp : ∀ A ∈ F, A.card < b → x ∈ A ∧ y ∈ A) (j : ℕ) :
    let E := (crookedMembers F).filter (fun A => A.card < b)
    priceTable n b j * (crookedMembers F).card ≤ priceBudget n b j (n-2) F E := by
  intro E
  have sub : E ⊆ crookedMembers F := filter_subset _ _
  have hf : E ⊆ F := sub.trans (filter_subset _ _)
  have h := jain_pair hF sub hxy (fun A ha => hp A (hf ha) (mem_filter.mp ha).2)
    (on_board hF sub)
  rw [Nat.card_Icc,Nat.add_sub_cancel] at h
  exact priced_partition hF hb h (fun _ ha he =>
    le_of_not_gt fun hlt => he (mem_filter.mpr ⟨ha,hlt⟩)) j

theorem root_partition (hF : Admissible n F) {c : ℕ} (hc : c ∈ Icc 1 n)
    {B : Finset ℕ} (hB : B ∈ F) (hom : c ∉ B) (hb : 2 ≤ B.card)
    (hmin : ∀ A ∈ F, c ∉ A → B.card ≤ A.card) (j : ℕ) :
    priceTable n B.card j * (crookedMembers F).card ≤
      priceBudget n B.card j (contactBudget n B.card) F (rootedMembers (crookedMembers F) c) := by
  have h := rooted_contact hF hc hB hom
  have he : (rootedMembers (crookedMembers F) c).card ≤ contactBudget n B.card := by
    unfold contactBudget
    omega
  exact priced_partition hF hb he (fun A ha hex => hmin A (mem_filter.mp ha).1
    (fun h => hex (mem_filter.mpr ⟨ha,h⟩))) j

#print axioms pair_partition
#print axioms root_partition
end Erdos272.Nonstarred.Cutoff820.AllOrders
