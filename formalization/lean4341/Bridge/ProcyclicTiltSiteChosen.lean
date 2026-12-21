import Bridge.ProcyclicTiltSitePlan
import Bridge.PowerLocalPivot

/-!
# The whole selected width-one list, without endpoint deletion

The set is fixed on each silent fibre. The exposure may use any ordering.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site
open Filter Finset
open scoped Topology Classical


open ECPoints.PowerLocal ECPoints.PowerLocal.Box
open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Conductor.HaarFinite.Tame
open ECPoints.Global.NorthBridge ECPoints.Statement
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
attribute [local instance] isGalois_fixedField


variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (d : ℕ) (π : G →* Sampling.Cyclic p (d+1))
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : PrimeSet)
    (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (hb : ∀ q, IsBadPrime E p q → q ∈ ({p} ∪ S : PrimeSet))
    {X : ℝ} {C : Subgroup G} (φ : ↥(MarkedSpace G X))
    (A : Box.Silent X (reduced S (markedCoordinates p hp hG φ)) (MarkedData.width E p) C)

local notation "f₀" => markFiber p S hp hG φ A
local notation "J₀" => activeSites E p S hp hG d π φ

def selected : PrimeSet :=
  (J₀).filter (fun q => Intervals.selected X q ∧ MarkedData.width E p q = 1)

local notation "Q₀" => selected p d π E S hp hG φ

include hb in
theorem mem_selected (q : Nat.Primes) :
    q ∈ (Q₀) ↔ q ∉ ({p} ∪ S : PrimeSet) ∧
      (Intervals.selected X q ∧ MarkedData.width E p q = 1) ∧
        inertiaType φ.val q ∈ Margin.active π := by
  have h : q ∈ (J₀) ↔ q ∈ MarkedData.active E p (π.comp φ.val.val) ∧
      q ∉ ({p} ∪ S : PrimeSet) := by
    rw [← mem_coe,← active_candidates E p S hp hG d π hb φ]
    rfl
  rw [selected,mem_filter,h]
  constructor
  · rintro ⟨⟨ha,hq⟩,ht⟩
    exact ⟨hq,ht,live_type p d π E hG φ.val ha⟩
  rintro ⟨hq,ht,hC⟩
  refine ⟨⟨⟨fun bad => hq (hb q bad),?_,by rw [ht.2]; decide⟩,hq⟩,ht⟩
  rw [ramified_iff_image_ne_bot p d π,Pivot.image]
  exact ((Margin.mem_active π).mp hC).2

include hb in
theorem same_selected (y : A.Fiber) :
    (Q₀) = selected p d π E S hp hG ((f₀) y) := by
  ext q
  rw [mem_selected p d π E S hp hG hb,mem_selected p d π E S hp hG hb]
  refine and_congr_right fun ho => and_congr_right fun ht => ?_
  rw [type_eq p E S hp hG φ A y ho (by rw [ht.2]; decide)]

include hb in
theorem selected_slots : Slots p d π E S (↑(Q₀)) φ.val X (Q₀).toList := by
  refine ⟨nodup_toList _,?_,?_,?_,?_⟩
  · exact fun q hq => ((mem_selected p d π E S hp hG hb φ q).mp (mem_toList.mp hq)).2.2
  · exact fun q hq => ((mem_selected p d π E S hp hG hb φ q).mp (mem_toList.mp hq)).1
  · exact fun q hq => ((mem_selected p d π E S hp hG hb φ q).mp (mem_toList.mp hq)).2.1
  · exact fun _ hq => mem_toList.mp hq


include hb in
theorem chosen_count_eq (D : Subgroup G) (hd : D ∈ Margin.active π) :
    chosenNumber E p S D 1 X φ.val =
      (((Q₀).toList.map (inertiaType φ.val)).count D : ℝ) := by
  let I := (Q₀).filter fun q => inertiaType φ.val q = D
  have hh (q : Nat.Primes) :
      (q ∉ ({p} ∪ S : PrimeSet) ∧ (Intervals.selected X q ∧ MarkedData.width E p q = 1)
        ∧ inertiaType φ.val q = D) ↔ q ∈ I := by
    rw [mem_filter,mem_selected p d π E S hp hG hb]
    exact ⟨fun h => ⟨⟨h.1,h.2.1,h.2.2.symm ▸ hd⟩,h.2.2⟩,fun h => ⟨h.1.1,h.1.2.1,h.2⟩⟩
  rw [slots_count φ.val _ (nodup_toList _),toList_toFinset]
  exact congrArg (fun a : ℕ => (a : ℝ))
    ((Nat.card_congr (Equiv.subtypeEquivRight hh)).trans
      ((Nat.card_eq_fintype_card (α := ↥I)).trans (Fintype.card_coe I)))

include hb in
theorem no_debit :
    debitCount p d π E S ⟨X,φ⟩ (Q₀).toList = 0 := by
  have hs := selected_slots p d π E S hp hG hb φ
  have h := slot_loss p d π E S _ φ.val X _ hs
  refine h.symm.trans (sum_eq_zero ?_)
  exact fun D hd => sub_eq_zero.mpr (chosen_count_eq p d π E S hp hG hb φ D hd)

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site.mem_selected
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site.same_selected
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site.selected_slots
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site.chosen_count_eq
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site.no_debit
