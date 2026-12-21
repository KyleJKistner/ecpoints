import Bridge.ProcyclicColumns
import Bridge.PrimePresentation

/-!
# The arithmetic family for signed tuples on the rational Galois quotient

The plane, twist, determinant, mixed trace, compact duality and transport
are supplied here. The input local data consist of the computed sites
for the signed action and their two rank and silence conditions.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8400
set_option synthInstance.maxHeartbeats 450000

namespace ECPoints.Global.NorthBridge.Signed
open OAI.NumberTheory.Transcendence Arith
open ECPoints.Global.Arithmetic (supQ)
open Selmer KummerPreimage Primitive Matrix
open Selmer.SwitchRing Selmer.SwitchRing.Frame Selmer.SwitchRing.Frame.Arithmetic
open Function Topology

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) {s : Set Nat.Primes}
  (hp : p ∈ s) (good : ∀ q ∉ s, Ramification.Good E q)
  {J : Type} [CommRing J] [StarRing J] (C : Cyclo.Data J (ZMod p) p.val)
  (complete : Complete C.π)
  (χ : Additive (GKS (supQ s)) →+ Fin p.val)
  (lc : LC₁ (𝓝) (fun g => χ (.ofMul g)))

local notation "D₀" => tateData E p hp good
local notation "P" => unramifiedPoints E s
local notation "R" => GKS (supQ s)
local notation "U" => tupleModel C (TateData.prime D₀) (P)
local notation "f" => TateData.coefficient D₀ C complete

local notation "D" => data E p hp good C complete χ lc
local notation "A" => matrix E p hp good C complete χ
local notation "d" => multiplier E p hp good C complete

local notation "u" => frame E p hp good C complete χ lc
local notation "ρ₀" => act E p hp good C complete χ lc
open Boundary ResidualRows KummerControl Normalize Duality ContinuousFibre
open Module (Basis)

variable (M : Prime.Marks s)
local notation "B" => Prime.sites NorthBridge.point M
variable
  [StarRing (ZMod p)] [TrivialStar (ZMod p)]
  {ι : Type} [Fintype ι] [DecidableEq ι]
  (ψ : ι → Additive (GKS (supQ s)) →+ Fin p.val)
  {m : ℕ} (n : ℕ) (hm : 0 < m) (bound : m ≤ (p.val-1)*(n+1))
  (Q : FixedDiagram (Prime.sites NorthBridge.point M) (𝓝) (fun _ => 𝓝)
    (reduce (matrix E p hp good C complete χ) (C.fJ m)) (ν ψ))
  (G : Diagram (Prime.sites NorthBridge.point M)
    (Frame.action (matrix E p hp good C complete χ) C.ρ) (𝓝) (fun _ => 𝓝))
  {l : s → ℕ}
  (Y : letI := tupleModule C (tateData E p hp good).prime (unramifiedPoints E s)
       ∀ v, ComputedSite C hm (matrix E p hp good C complete χ) (ν ψ)
         (multiplier E p hp good C complete) Q G (data E p hp good C complete χ lc)
         (frame E p hp good C complete χ lc) (act E p hp good C complete χ lc) v (l v))
  (extra : 0 < l ⟨p,hp⟩) (odd : 2 < p.val)
  (silent : (G.pos M.q₀).u0 = ⊥)
  [Fintype s] {t : Type} [Fintype t] [DecidableEq t]
  (b : Basis t (ZMod p) (GlobalSelmer G))


include Y extra odd silent in
theorem signed_family :
    letI := tupleModule C (D₀).prime (P)
    TupleTransport C (D₀) complete χ ψ lc (U) (A) (u) (ρ₀) ∧
    (2 ≤ m → Injective (specialize (ι := ι) (C.reduced_root m))) ∧
    Prime.Presented hp M n C hm (A) (ν ψ) (d) Q G (D) (u) (ρ₀) bound Y odd b := by
  let := tupleModule C (D₀).prime (P)
  exact ⟨tuple_transport E p hp good C complete χ lc ψ,
    Prime.present hp M n C hm (A) (ν ψ) (d) Q G (D) (u) (ρ₀) bound
      (hasDet E p hp good C complete χ lc) Y extra odd (det E p hp good C complete bound)
      silent b⟩

end ECPoints.Global.NorthBridge.Signed

#print axioms ECPoints.Global.NorthBridge.Signed.signed_family
