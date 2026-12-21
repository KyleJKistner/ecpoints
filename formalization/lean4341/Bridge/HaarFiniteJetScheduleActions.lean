import Bridge.HaarFiniteJetFieldSupport
import Bridge.HaarFiniteJetStageDirections
import Bridge.HaarFiniteJetOldActions

/-!
# Prefix action and earlier directions for the actual selected array

Only the clean pair schedule is needed here. Both the support of the
prefix scalar and the reduced list of characters are consequences of
that schedule.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8700
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite

open OAI.NumberTheory.Transcendence Arith
open OAI.NumberTheory.RankCircuits.XL Reef
open ECPoints.Global.Arithmetic (supQ)
open ECPoints.Global ECPoints.Global.NorthBridge ECPoints.Curve
open Selmer Selmer.Primitive Selmer.SwitchRing ReadRing DualNumber TrivSqZeroExt ResidualRows Matrix
open scoped Classical Fin.CommRing ECPoints.Tate

variable {p : Nat.Primes} {k j l d : ℕ} {Γ I : Type} [Group Γ]
    (place : Fin j × Fin l ↪ I) (q : Fin j × Fin l) (V : ResidualMatrix p d)
    (ψ : I → Additive Γ →+ Fin (p.val ^ (k + 1))) (r : Fin j × Fin l → ℕ)

theorem oldArrayTest_neg (i : I) :
    letI := signedStar (ZMod p.val) (↥(earlier r q)) (j - 1)
    star ((oldArrayTest place q V ψ r).t i).fst = -((oldArrayTest place q V ψ r).t i).fst := by
  let _ := signedStar (ZMod p.val) (↥(earlier r q)) (j - 1)
  by_cases hi : i ∈ Set.range (previousPositions place q r)
  · obtain ⟨y, rfl⟩ := hi
    change star ((oldArrayTest place q V ψ r).t (place y.val)).fst =
      -((oldArrayTest place q V ψ r).t (place y.val)).fst
    rw [oldArrayTest_variable]
    exact star_variable (ZMod p.val) _ (j - 1) y
  · rw [oldArrayTest_absent place q V ψ r i hi, star_zero, neg_zero]

open ECPoints.Global.Prime.Excision
open Selmer.SwitchRing.Frame (Two)

theorem dual_char (p : Nat.Primes) (D : Type) [CommRing D] [Algebra (ZMod p.val) D] :
    (p.val : D[ε]) = 0 := by
  simpa only [map_natCast, map_zero] using congrArg
    ((algebraMap D D[ε]).comp (algebraMap (ZMod p.val) D)) (ZMod.natCast_self p.val)

namespace PairSchedule

variable [Fintype I] {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {χ : ProfileChar p k} {δ : I → ProfileChar p k}
    {place} (C : PairSchedule E δ place) (S : SwitchSource E χ δ)
    (aux : S.Auxiliary)
    (K : Coef.Model p.val (p.val ^ (k + 1)))

local instance arrayStar (p : Nat.Primes) {j l : ℕ} (r : Fin j × Fin l → ℕ) (q : Fin j × Fin l) :
    StarRing (OldRing p r q) := signedStar (ZMod p.val) (↥(earlier r q)) (j - 1)

local notation "Q" => C.step r q S aux
local notation "B" => C.retained r q S aux
local notation "T" => Set.range (previous place r q)
local notation "R" => OldRing p r q
local notation "J" => oldArrayTest place q V S.changeBy r
local notation "A" => Higher.matrix E p k S.prime S.good K S.baseline

theorem array_directions (σ : (R) →ₐ[ZMod p.val] ZMod p.val) :
    ∃ U : Prefix.Action point (Q).sites.stage ((Q).restricted K) σ,
      (∀ (g : GKS (supQ S.sites)) (x : Two → (R)),
        U.β (Prime.project (B).keep g) x = (J).oldScalar g •
          (((A) g).map ((algebraMap (ZMod p.val) (R)).comp K.C.ρ) *ᵥ x)) ∧
      Nonempty (Prefix.Action.Directions U (T)) := by
  have off : ∀ i, i ∉ (T) → ((J).t i).fst = 0 :=
    oldArrayTest_absent place q V S.changeBy r
  have neg : ∀ i, star ((J).t i).fst = -((J).t i).fst :=
    oldArrayTest_neg place q V S.changeBy r
  have supp := C.supported r q S aux (J).t off
  have ch := dual_char p (R)
  obtain ⟨ψ₀, lc, pass⟩ := C.earlier_fields r q S aux
  exact ⟨(Q).prefixAction K σ (J).t (J).sq ch neg supp,
    (Q).prefixAction_apply K σ (J).t (J).sq ch neg supp (J).order,
    ⟨(Q).directions K σ (J).t (J).sq ch neg supp (T) off ψ₀ lc pass⟩⟩

end PairSchedule
end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.oldArrayTest_neg
#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.array_directions
