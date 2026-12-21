import Bridge.ProcyclicTiltMarked
import Bridge.ProcyclicTiltDeletion
import Bridge.HaarFiniteInertiaCount

/-!
# Counting actual slots against the measured inertia statistics
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt
open Filter Finset
open scoped Topology Classical


open ECPoints.PowerLocal
variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (d : ℕ)
    (π : G →* Sampling.Cyclic p (d+1))

local notation "M" => Sampling.Cyclic p (d+1)

open ECPoints.Conductor ECPoints.Statement ECPoints.Global.NorthBridge
open ECPoints.Conductor.HaarFinite.Tame
open OAI.NumberTheory.RankCircuits.XL North Module
attribute [local instance] isGalois_fixedField

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : PrimeSet) (T : Set Nat.Primes)
   (hp : 3 ≤ p.val) (hG : IsPGroup p.val G) (φ : MarkedExt G)

theorem slots_count (l : List Nat.Primes) (hl : l.Nodup) (D : Subgroup G) :
    (l.map (inertiaType φ)).count D =
      (l.toFinset.filter (fun q => inertiaType φ q = D)).card := by
  simp only [List.count_eq_countP,List.countP_map,hl.card_eq_countP,
    Function.comp_def,Bool.beq_eq_decide_eq]

theorem tally_card (I : PrimeSet) (D : Subgroup G) (j : ℕ) :
    tally (fun q : ↥I => inertiaType φ q.val)
      (fun q => MarkedData.width E p q.val) D j =
    ((I.filter fun q => MarkedData.width E p q = j ∧ inertiaType φ q = D).card : ℝ) := by
  rw [tally,natCast_card_filter,natCast_card_filter,
    ← sum_coe_sort I (fun q => if MarkedData.width E p q = j ∧ inertiaType φ q = D
      then (1 : ℝ) else 0)]

/-- The target of the injection is finite, since it is supported on
ramified primes. This matters because the count uses 'Nat.card'. -/
theorem sites_le (D : Subgroup G) (hd : D ≠ ⊥) (test : Nat.Primes → Prop)
    (I : PrimeSet) (hi : ∀ q ∈ I, q ∉ S ∧ test q ∧ inertiaType φ q = D) :
    (I.card : ℝ) ≤ inertiaCount S D test φ := by
  let A := {q : Nat.Primes | q ∉ S ∧ test q ∧ inertiaType φ q = D}
  have hf : A.Finite := by
    have he := eventually_cofinite.mp (unramified_eventually φ.val (marked_lc φ))
    refine he.subset ?_
    intro q hq h
    have heq : inertiaType φ q = D := hq.2.2
    apply hd
    rw [← heq,inertiaType,marked_inertiaImage_eq]
    apply bot_unique
    rintro _ ⟨i,hi,rfl⟩
    exact Subgroup.mem_bot.mpr (h i hi)
  have : Finite ↥A := hf
  let f : ↥I → ↥A := fun q => ⟨q.val,hi q.val q.property⟩
  have inj : Function.Injective f := fun _ _ e => Subtype.ext (congrArg (fun z : ↥A => z.val) e)
  have le := Nat.card_le_card_of_injective f inj
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at le
  exact Nat.cast_le.mpr le


end ECPoints.Curve.Sampling.Moments.Counts.Tilt

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.slots_count
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.tally_card
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.sites_le
