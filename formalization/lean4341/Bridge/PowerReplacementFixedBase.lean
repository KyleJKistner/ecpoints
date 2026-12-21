import Bridge.PowerReplacementBaseline
import Bridge.ProcyclicInertiaGeneration

/-!
# Reusing the same baseline across records

The projected baseline character only depends on its projected
inertia data outside the deleted tame positions. The integer for
the field screen depends on full supports, with no need to retain
the individual nonzero generator values.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 130000
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix Selmer Filter
open scoped MatrixGroups Matrix Classical Topology
namespace ECPoints.PowerLocal.Replacement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Global.NorthBridge
open MarkedData Module NumberField
variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {d m : ℕ}
open Positions Selmer.Support
open Assignment (Inputs)
open ECPoints.Conductor ECPoints.Conductor.HaarFinite
open ECPoints.Statement
namespace Removed
variable {G : Type} [CommGroup G] [Fintype G] {a : ℕ} {X : ℝ}
  (ℓ : G →* Sampling.Cyclic p (d+1)) (T : PrimeSet) (y : Tame.Coordinates p a G X)

variable {b : ℕ} {Y : ℝ} (z : Tame.Coordinates p b G Y)

theorem baseline_eq
    (wildEq : ∀ g ∈ inertia p, ℓ (Tame.wild y.1 (North.loc p g)) =
      ℓ (Tame.wild z.1 (North.loc p g)))
    (tameEq : ∀ q ∉ T, q ≠ p → ℓ (PowerLocal.Split.value y.2 q) =
      ℓ (PowerLocal.Split.value z.2 q)) :
    baseline ℓ T y = baseline ℓ T z := by
  have ht : (baseline ℓ T y / baseline ℓ T z).range ≤ ⊥ := by
    apply InertiaGeneration.range_le _ ((lc ℓ T y).div (lc ℓ T z))
    rintro q _ ⟨g,hg,rfl⟩
    apply Subgroup.mem_bot.mpr
    change baseline ℓ T y (North.loc q g) / baseline ℓ T z (North.loc q g) = 1
    apply div_eq_one.mpr
    by_cases hp : q = p
    · subst q
      rw [wild ℓ T y g hg,wild ℓ T z g hg,wildEq g hg]
    by_cases hd : q ∈ T
    · rw [blank ℓ T y hp hd hg,blank ℓ T z hp hd hg]
    · have eq := (original ℓ T y hp hd).trans ((tameEq q hd hp).trans (original ℓ T z hp hd).symm)
      exact Tame.same_on_inertia p q hp InertiaType.cyclic_p (lc ℓ T y) (lc ℓ T z) eq g hg
  exact MonoidHom.ext fun g => div_eq_one.mp (Subgroup.mem_bot.mp (ht ⟨g,rfl⟩))

theorem divisor_eq
    (wildEq : ∀ g ∈ inertia p, Tame.wild y.1 (North.loc p g) = 1 ↔
      Tame.wild z.1 (North.loc p g) = 1)
    (tameEq : ∀ q ∉ T, PowerLocal.Split.value y.2 q = 1 ↔ PowerLocal.Split.value z.2 q = 1) :
    divisor T y = divisor T z := by
  have hw : Tame.cost y.1 = Tame.cost z.1 :=
    congrArg (fun e => p.val ^ e) (ConductorDepth.depth_eq_of_inertia_ker_eq p _
      (Tame.wild_bound y.1) _ (Tame.wild_bound z.1) wildEq)
  have hs : PowerLocal.Split.support (Tame.reduced T y) =
      PowerLocal.Split.support (Tame.reduced T z) := by
    change PowerLocal.Split.support (PowerLocal.Split.keep T y.2) =
      PowerLocal.Split.support (PowerLocal.Split.keep T z.2)
    rw [PowerLocal.Split.support_keep,PowerLocal.Split.support_keep]
    ext q
    rw [Finset.mem_sdiff,Finset.mem_sdiff,← PowerLocal.Split.value_ne_one_iff,
      ← PowerLocal.Split.value_ne_one_iff]
    by_cases h : q ∈ T
    · simp [h]
    · exact and_congr (not_congr (tameEq q h)) Iff.rfl
  rw [divisor,divisor,hw,← PowerLocal.Split.modulus_support (Tame.reduced T y),
    ← PowerLocal.Split.modulus_support (Tame.reduced T z),hs]

end Removed
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.Removed.baseline_eq
#print axioms ECPoints.PowerLocal.Replacement.Removed.divisor_eq
