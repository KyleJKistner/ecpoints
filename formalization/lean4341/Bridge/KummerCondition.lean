import Bridge.KummerRank
import Selmer.WildDual
import Bridge.CurveLagrangian

/-!
# Kummer local conditions on continuous cochains

The positive complex in degrees zero and one contains all primitives
and the full preimage of the prescribed subspace of H¹. Its cohomology
identifies with precisely that subspace. For a Kummer condition on E[p]
we recover the point group modulo p.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

namespace ECPoints.Local.Points
open Selmer Primitive Bar ContinuousFibre FibreSubgroup ResidualRows
open Filter
variable {k V G : Type*} [Field k] [AddCommGroup V] [Module k V] [Group G]
    {L : G →* Module.End k V} {N : G → Filter G}
    (act : LC₁ N L) (U : Submodule k (PlaceH1 L N))

def precycles : Submodule k (G → V) :=
  (U.comap (placeBoundaries L N).mkQ).map (placeCycles L N).subtype

theorem mem_precycles (z : placeCycles L N) :
    z.val ∈ precycles U ↔ (placeBoundaries L N).mkQ z ∈ U := by
  constructor
  · rintro ⟨y,hy,ey⟩
    exact (show y = z from Subtype.ext ey) ▸
      (show (placeBoundaries L N).mkQ y ∈ U from hy)
  · exact fun h => ⟨z,h,rfl⟩

def condition : Positive L N where
  u0 := ⊤
  u1 := precycles U
  u2 := ⊥
  u3 := ⊥
  lc1 := by rintro _ ⟨z,_,rfl⟩; exact z.property.1
  lc2 := by intro z hz; rw [show z = 0 from hz]; exact (c2 k V N).zero_mem
  lc3 := by intro z hz; rw [show z = 0 from hz]; exact (c3 k V N).zero_mem
  low := by
    intro w _
    let z : placeCycles L N := ⟨_,d0_lc act w,d1_d0 L w⟩
    exact (mem_precycles U z).mpr (by
      rw [show (placeBoundaries L N).mkQ z = 0 from
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨w,rfl⟩]
      exact U.zero_mem)
  mid := by rintro _ ⟨z,_,rfl⟩; exact z.property.2
  high := by
    intro z hz
    change d2 L z = 0
    rw [show z = 0 from hz]
    funext g h i
    simp [d2]

theorem faithful : AtPlace (condition act U) :=
  AtPlace.of_primitive (fun _ _ => Submodule.mem_top)

theorem image_condition : placeImage L N (condition act U).u1 = U := by
  apply Submodule.ext
  intro c
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact (mem_precycles U z).mp hz
  · intro hc
    obtain ⟨z,rfl⟩ := (placeBoundaries L N).mkQ_surjective c
    exact ⟨z,(mem_precycles U z).mpr hc,rfl⟩

def conditionEquiv : PositiveH1 (condition act U) ≃ₗ[k] U :=
  (LinearEquiv.ofInjective _ (KummerPreimage.Wild.projection_injective _ (faithful act U))).trans
    (LinearEquiv.ofEq _ _ ((KummerPreimage.Wild.projection_range _).trans (image_condition act U)))

open ScalarRealization ArithDual ArithDual.Audit
theorem good_iff [StarRing k] [TrivialStar k] {χ : G →* k} {f : Translation.Form k V}
    (H : Conditions χ N)
    (sim : ∀ g x y, f.pair (L g x) (L g y) = χ g * f.pair x y) :
    (condition act U).Good f χ ↔ ∀ x ∈ U, ∀ y ∈ U, localCup act H sim x y = 0 := by
  constructor
  · intro good x hx y hy
    rw [← image_condition act U] at hx hy
    exact positive_zero act H sim
      _ good x hx y hy
  · intro iso
    refine Or.inr ⟨rfl,?_⟩
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact (H.cls_zero
      (localCycle act sim x y)).mp
      (iso ((placeBoundaries L N).mkQ x) hx ((placeBoundaries L N).mkQ y) hy)

end ECPoints.Local.Points

namespace ECPoints.Curve
open Selmer Primitive Bar ContinuousFibre ResidualRows FibreSubgroup ArithDual ArithDual.Audit
open Module Local.Points
open scoped Topology ECPoints.Tate

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes)
local notation "k" => ZMod p

def kummerCondition := condition (local_lc E p q) (kummerSpace E p q)

theorem kummer_atPlace : AtPlace (kummerCondition E p q) := faithful _ _

theorem kummer_image : Pos (kummerCondition E p q) = kummerSpace E p q := image_condition _ _

def positivePoints : localQuot E p q ≃+ PositiveH1 (kummerCondition E p q) :=
  (pointsEquiv E p q).trans
    (conditionEquiv (local_lc E p q) (kummerSpace E p q)).symm.toAddEquiv

theorem kummer_dim (hp : 3 ≤ p.val) (h : PointIndex E p q) :
    finrank k (Pos (kummerCondition E p q)) =
      finrank k (localSecond E p q) + if q = p then 1 else 0 := by
  rw [kummer_image]
  have e := (kummer_half_iff E p q hp).mpr h
  rw [euler_at E p q hp] at e
  exact (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) e).symm

theorem condition_good_iff (b : Coordinates p) (U : Submodule k (classesAt E p q)) :
    (condition (local_lc E p q) U).Good (volume p b) (localScalar p q) ↔
    ∀ x ∈ U, ∀ y ∈ U, localPairing E p q b x y = 0 := by
  exact good_iff _ _ (scalar_conditions p q) (volume_sim E p q b)

end ECPoints.Curve

#print axioms ECPoints.Curve.kummer_atPlace
#print axioms ECPoints.Curve.positivePoints
#print axioms ECPoints.Curve.kummer_dim
#print axioms ECPoints.Curve.condition_good_iff
