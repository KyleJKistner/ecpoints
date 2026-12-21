import Bridge.ProcyclicLinearClasses
import Bridge.ProcyclicAbsoluteSel

/-!
# The geometric tests on full switched Galois cohomology

Identify the absolute H¹ of the switched coefficients with the actual
primary-tuple H¹ for the total character. Test membership at every
finite place on the original cocycle, before taking any quotient.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 250000

namespace ECPoints.Global.NorthBridge.Signed
open OAI.NumberTheory.Transcendence Arith
open ECPoints.Global.Arithmetic (supQ)
open Selmer KummerPreimage Primitive Matrix
open Selmer.SwitchRing Selmer.SwitchRing.Frame Selmer.SwitchRing.Frame.Arithmetic
open Function Filter Topology Boundary ContinuousFibre Normalize
open ECPoints.PadicChart
open OAI.NumberTheory.RankCircuits.XL
open KummerPreimage.Tower

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) {s : Set Nat.Primes}
  (hp : p ∈ s) (good : ∀ q ∉ s, Ramification.Good E q)
  {J : Type} [CommRing J] [StarRing J] (C : Cyclo.Data J (ZMod p) p.val)
  (complete : Complete C.π) (χ : Additive (GKS (supQ s)) →+ Fin p.val)
  (lc : LC₁ (𝓝) (fun g => χ (.ofMul g)))

local notation "D₀" => tateData E p hp good
local notation "P" => unramifiedPoints E s
local notation "D" => data E p hp good C complete χ lc
local notation "u" => frame E p hp good C complete χ lc
local notation "A₀" => matrix E p hp good C complete χ
local notation "ρ₀" => act E p hp good C complete χ lc
local notation "X₀" => Tuples p.val (P)
local notation "T₀" => absolutePrimary E p
local notation "W₀" => signedTower E p hp good C complete χ lc
local notation "c₀" => signedCompatible E p hp good C complete χ lc
local notation "V₀" => signedGroup E p hp good C complete χ lc
local notation "b₀" => primaryEquiv E p hp good C complete χ lc

variable {ι : Type*} [Fintype ι]
  (ψ : ι → Additive (GKS (supQ s)) →+ Fin p.val) (e : ι → Fin p.val) (m : ℕ)
local notation "η₀" => total χ ψ e
local notation "ξ₀" => pullCharacter p (η₀)

open Bar FibreSubgroup AllPlaces
local notation "H₀" => switched E p hp good C complete χ lc ψ e m
local notation "H₁" => MonoidHom.comp (H₀) (π s)
local notation "M₀" => absoluteModule E p C
local notation "H₂" => absoluteRep E p C (ξ₀)
local notation "β" => primaryLinear E p C hp good complete χ lc

omit [E.IsElliptic] in
theorem absoluteChar_pull (q : Nat.Primes) :
    absoluteChar p (pullCharacter p χ) q = localChar p χ q := by
  apply AddMonoidHom.ext
  intro g
  change χ (.ofMul (π s (North.loc q g.toMul))) =
    χ (.ofMul (Prime.loc point s q g.toMul))
  rw [loc_square]

theorem linear_act :
    letI := M₀
    ∀ g x, (β) ((H₁) g x) = (H₂) g ((β) x) :=
  switched_absolute E p hp good C complete χ lc ψ e m

local notation "a₀" => linear_act E p hp good C complete χ lc ψ e m

noncomputable def absoluteClasses :
    letI := M₀
    H1 (H₁) (𝓝) ≃ₗ[J] H1 (H₂) (𝓝) :=
  letI := M₀
  LinearClasses.classes (β) (a₀) (𝓝)

local notation "h₀" => absoluteClasses E p hp good C complete χ lc ψ e m

theorem geometric_tests (z : cycles (H₁) (𝓝)) :
    letI := M₀
    (h₀) ((boundaries (H₁) (𝓝)).mkQ z) ∈ absoluteSelWith E p C (ξ₀) ↔
      ∀ q : Nat.Primes, Principal (Twist.localU E p q (localChar p (η₀) q))
        (fun g => localMap E p q s (z.val (North.loc q g)).val) := by
  let := M₀
  refine (absolute_mem E p C (ξ₀) (LinearClasses.cocycles (β) (a₀) (𝓝) z)).trans ?_
  apply forall_congr'
  intro q
  rw [absoluteChar_pull]
  rfl

end ECPoints.Global.NorthBridge.Signed

#print axioms ECPoints.Global.NorthBridge.Signed.absoluteClasses
#print axioms ECPoints.Global.NorthBridge.Signed.geometric_tests
