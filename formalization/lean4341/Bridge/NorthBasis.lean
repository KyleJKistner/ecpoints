import Bridge.TransportBaseline
import Bridge.TransportSelmer
import Bridge.PrimeDiagram
import Bridge.NorthVanishing
import Bridge.ProcyclicTate

/-!
# Residual Galois action of a signed baseline

The geometric first-kernel coordinates on the restricted group give
the same representation in every signed baseline. At a quiet prime
all closed cochains are principal, independently of the presentation
of a positive condition.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 7300
namespace ECPoints.Global.NorthBridge
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open ECPoints.Curve ECPoints.Local.Points
open Function Filter Topology Module
open Arithmetic (supQ)
open Selmer Primitive Bar Boundary ContinuousFibre ResidualRows
open Selmer.SwitchRing.Frame.Arithmetic
open scoped ECPoints.Tate

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) {s : Set Nat.Primes}
  (hp : p ∈ s) (good : ∀ q ∉ s, Ramification.Good E q)
  {J : Type} [CommRing J] [StarRing J]
  (C : Cyclo.Data J (ZMod p) p.val) (f : ℤ_[p] →+* J)
  (χ : Additive (GKS (supQ s)) →+ Fin p.val)

local notation "D" => tateData E p hp good
local notation "k" => ZMod p
local notation "V" => Leaf p
local notation "L" => action E p (allowed_good E p hp good)

abbrev signedAction : Representation k (GKS (supQ s)) (V) :=
  SwitchRing.Frame.action
    (baseline C χ (KummerPreimage.baseMatrices (D).action (D).basis f)) C.ρ

local notation "B" => signedAction E p hp good C f χ

theorem signed_eq : (B) = (L) :=
  Transport.action_eq C (D) f χ (first_action E p hp good)

theorem signed_at (q : Nat.Primes) :
    (B).comp (Prime.loc point s q) = localRep E p q := by
  rw [signed_eq,action_prime]

theorem signed_act (g : GKS (supQ s)) (x : V) :
    (LinearEquiv.refl k (V)) ((B) g x) = (L) g ((LinearEquiv.refl k (V)) x) := by
  rw [signed_eq]
  rfl

theorem signed_lc : IsLocallyConstant (B) := by
  rw [signed_eq]
  exact action_lc E p _

theorem signed_det (g : GKS (supQ s)) :
    LinearMap.det ((B) g) = Prime.character hp g := by
  rw [signed_eq]
  exact action_det E p _ hp g

theorem signed_fixed_iff (x : V) :
    (∀ g, (B) g x = x) ↔ ∀ g, Curve.residual E p g x = x := by
  rw [signed_eq]
  constructor
  · intro h g
    rw [← action_π E p (allowed_good E p hp good)]
    exact h _
  · intro h g
    obtain ⟨g,rfl⟩ := π_surjective s g
    rw [action_π]
    exact h _


variable (odd : 2 < p.val) {q : Nat.Primes} (h : Quiet E p q)

include odd h in
theorem quiet_at : Subsingleton (PlaceH1 ((B).comp (Prime.loc point s q)) (𝓝)) := by
  rw [signed_at]
  exact quiet_classes E p odd h

include odd h in
theorem quiet_all (P : Positive ((B).comp (Prime.loc point s q)) (𝓝))
    (z : placeCycles ((B).comp (Prime.loc point s q)) (𝓝)) :
    z.val ∈ localImage P := by
  have := quiet_at E p hp good C f χ odd h
  apply (Transport.positive_iff P z).mpr
  rw [Subsingleton.elim ((placeBoundaries _ _).mkQ z) 0]
  exact Submodule.zero_mem _

variable [StarRing (ZMod p)] [TrivialStar (ZMod p)]

theorem signed_sim (g : GKS (supQ s)) (x y : V) :
    (SwitchRing.Frame.form k).pair ((B) g x) ((B) g y) =
      Prime.character hp g * (SwitchRing.Frame.form k).pair x y := by
  rw [← Prime.dual_apply,← Prime.dual_apply,signed_eq]
  exact action_sim E p _ (Prime.columns p) hp g x y

end ECPoints.Global.NorthBridge

#print axioms ECPoints.Global.NorthBridge.signed_eq
#print axioms ECPoints.Global.NorthBridge.quiet_all
#print axioms ECPoints.Global.NorthBridge.signed_sim
