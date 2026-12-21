import Bridge.ProcyclicTiltPrimeStage
import Bridge.ProcyclicSamplingLocal

/-!
# Actual old classes give simultaneous finite Frobenius tests
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Trial
open Filter Finset
open scoped Topology Classical

open ECPoints.PowerLocal ECPoints.PowerLocal.Replacement ECPoints.PowerLocal.Box
open ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record
open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Conductor.HaarFinite.Tame
open ECPoints.Global.NorthBridge ECPoints.Statement
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
attribute [local instance] isGalois_fixedField
set_option synthInstance.maxHeartbeats 300000

variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (d : ℕ) (π : G →* Sampling.Cyclic p (d+1))
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : PrimeSet)
    (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (hb : ∀ q, IsBadPrime E p q → q ∈ ({p} ∪ S : PrimeSet))
    {X : ℝ}

variable [Fintype ↥(MarkedSpace G X)] (K : Key G p d)

local notation "R₂" => panel p d π E S hp hG hb (X := X)

open ECPoints.Drift ECPoints.PowerLocal.Conditioning
local notation "H₂" => (R₂) K

variable (x : ↥(Tilt.Record.block p d π E S hp hG hb (X := X) K))

variable (i : Fin K.m) (y : ↥(Tilt.Record.block p d π E S hp hG hb (X := X) K))
    (hy : y ∈ prefixCell p d π E S hp hG hb K x i)
local notation "R₃" => Tree.Ordered.schedule (H₂) x
local notation "N₃" => kwConductor (fixedField x.val.val)
local notation "full₃" => π.comp x.val.val.val
local notation "U₃" => Tree.Ordered.schedule (H₂) y
local notation "q₃" => Schedule.place (U₃) i
local notation "k₃" => Pivot.degree p d π (K.C i)
local notation "ξ₃" => Schedule.prior (R₃) i
open ECPoints.Curve.Record (Cycle classes values fieldOf UnramClass level_support)
open Selmer.FibreSubgroup
open OAI.NumberTheory.RankCircuits.XL Reef

variable (w : (Tilt.Record.panel p d π E S hp hG hb K).Witness i x) (z : Fin 2 → Cycle E p) (hz : classes E p z = w.pair)

theorem cycles_of_witness :
    ∃ z : Fin 2 → Cycle E p, classes E p z = w.pair ∧
      LinearIndependent (ZMod p) (classes E p z) := by
  have h (j : Fin 2) := (boundaries (residual E p) (𝓝)).mkQ_surjective (w.pair j)
  choose z hz using h
  have e : classes E p z = w.pair := funext hz
  exact ⟨z,e,e.symm ▸ w.independent⟩

include hy hz in
theorem joint_iff (a : North.GQ) :
    (H₂).joint w y ↔
      Effective p (d+1) (k₃) ((ξ₃) (North.loc (q₃) (North.frob (q₃)))) ∧
      Vanish E p z (a * North.loc (q₃) (North.frob (q₃)) * a⁻¹) := by
  have well := ((U₃).selected_active ((H₂).valid y) i).1
  have hu (j : Fin 2) : restrictAt E p (q₃) (classes E p z j) ∈ unramifiedAt E p (q₃) := by
    rw [hz]
    exact unramified_before p d π E S hp hG hb K x i y hy _ (w.old j)
  rw [Tree.Ordered.joint,active_iff p d π E S hp hG hb K x i y hy,
    localization_test E p (q₃) z (fun e => well (.inl e))
      (by_contra fun h => well (.inr h)) hu a,hz]
  rfl

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Trial

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Trial.cycles_of_witness
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Trial.joint_iff
