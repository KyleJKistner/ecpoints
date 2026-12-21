import Bridge.ProcyclicWeil
import Bridge.Model
import PrimitiveInput

/-!
# Integral primitive columns on the restricted rational Galois group

All columns are fixed before choosing the precision or the switch
labels. The actual Tate determinant at p^r gives the required multiplier
at level m whenever m ≤ φ(N) r.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 175000
namespace ECPoints.Global.NorthBridge.Higher

open OAI.NumberTheory.Transcendence Arith
open ECPoints.Global.Arithmetic (supQ)
open Selmer KummerPreimage Primitive Matrix
open Selmer.SwitchRing Selmer.SwitchRing.Frame
open Selmer.SwitchRing.Frame.Arithmetic (TateData baseline)
open Function Topology ECPoints.PrimePowerSwitch

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (a : ℕ) {s : Set Nat.Primes}
  (hp : p ∈ s) (good : ∀ q ∉ s, Ramification.Good E q)
  (K : Coef.Model p.val (p.val ^ (a+1)))
  (χ : Additive (GKS (supQ s)) →+ Fin (p.val ^ (a+1)))
  (lc : LC₁ (𝓝) (fun g => χ (.ofMul g)))

local notation "D₀" => tateData E p hp good
local notation "P" => unramifiedPoints E s
local notation "R" => GKS (supQ s)
local notation "nS" => p.val^(a+1)
local notation "N₀" => (rfl : p.val^(a+1) = p.val^(a+1))
local notation "C" => K.C
local notation "T" => Core p.val (p.val^a) (nS) (P)
local notation "M" => tupleOrder (C) (D₀) (N₀) K.primitive (P)
local notation "rot" => tupleOrder_spec (C) (D₀) (N₀) K.primitive
local notation "plain₀" => plain (C) (D₀) (N₀) K.primitive K.complete (rot)
local notation "f" => coefficient (D₀) (C) K.complete


abbrev twist : (R) →* AddMonoid.End (T) :=
  letI := M
  PrimePowerSwitch.pointTwist (plain₀) χ

abbrev data :
    letI := M
    Points (C) p.val a (twist E p a hp good K χ) (𝓝) :=
  letI := M
  PrimePowerSwitch.pointData (plain₀) χ lc

abbrev matrix : (R) →* Matrix Two Two K.A :=
  baseline (C) χ (baseMatrices (D₀).action (D₀).basis (f))

abbrev multiplier : (R) →* K.A :=
  (f).toMonoidHom.comp (tateCharacter p hp)

local notation "D" => data E p a hp good K χ lc
local notation "A" => matrix E p a hp good K χ
local notation "d" => multiplier E p a hp good K

theorem det {m r : ℕ} (bound : m ≤ (nS).totient*r) (g : R) :
    traceScalar (C) (D₀).prime (N₀) K.primitive bound (Prime.powerCharacter hp r g) =
      (C).fJ m ((d) g) := by
  have eq : PrimePowerSwitch.multiplier (C) (D₀) (f) (N₀) K.primitive r
      (tateCharacter p hp) g = Prime.powerCharacter hp r g :=
    (ordinary_mod E p hp good r _).trans (tateCharacter_mod p hp r g)
  rw [← eq]
  exact multiplier_reduce (C) (D₀) (f) (N₀) K.primitive r (tateCharacter p hp) bound g

theorem small : smallChar (C) (d) = Prime.character hp :=
  MonoidHom.ext fun g => (residue_f (C) (D₀) (f) _).trans (tateCharacter_first p hp g)


theorem exists_frame :
    letI := M
    ∃ u : (Two → K.A) ≃ₗ[K.A] (D).T, (D).frameMatrix u = (A) ∧
      HasDet (A) (d) ∧
      (∀ g x, u ((A) g *ᵥ x) = (D).action g (u x)) ∧
      (∀ x, u ((f) ∘ x) = ordinaryMap (C) (D₀) (N₀) K.primitive K.complete (rot) (f)
        ((D₀).basis x)) ∧
      (∀ x, (D).tower.t 1 (u x) = ((D).first ((C).ρ ∘ x)).val) := by
  let := M
  exact comparison (C) (D₀) (N₀) K.primitive K.complete (rot) (f) χ lc
    (tateCharacter p hp) (tateLevels E p hp good)

def frame :
    letI := M
    (Two → K.A) ≃ₗ[K.A] (D).T :=
  (exists_frame E p a hp good K χ lc).choose

local notation "u" => frame E p a hp good K χ lc

include lc in
theorem hasDet : HasDet (A) (d) :=
  (exists_frame E p a hp good K χ lc).choose_spec.2.1

theorem act (g : R) (x : Two → K.A) :
    letI := M
    (u) ((A) g *ᵥ x) = (D).action g ((u) x) :=
  (exists_frame E p a hp good K χ lc).choose_spec.2.2.1 g x

theorem ordinary (x : Two → ℤ_[p]) :
    letI := M
    (u) ((f) ∘ x) = ordinaryMap (C) (D₀) (N₀) K.primitive K.complete (rot) (f)
      ((D₀).basis x) :=
  (exists_frame E p a hp good K χ lc).choose_spec.2.2.2.1 x

theorem first (x : Two → K.A) :
    letI := M
    (D).tower.t 1 ((u) x) = ((D).first ((C).ρ ∘ x)).val :=
  (exists_frame E p a hp good K χ lc).choose_spec.2.2.2.2 x


theorem first_value (x : Two → K.A) (i : Fin (nS)) :
    letI := M
    ((D).tower.t 1 ((u) x)).val i = ((D₀).first ((C).ρ ∘ x)).val := by
  let := M
  rw [first E p a hp good K χ lc]
  rfl

theorem twist_apply (g : R) (x : T) (i : Fin (nS)) :
    (twist E p a hp good K χ g x).val i =
      geomAction E s g (x.val (i - χ (.ofMul g))) := by
  let := M
  exact signed_coordinate (C) (D₀) (N₀) K.primitive K.complete (rot) χ g x i

end ECPoints.Global.NorthBridge.Higher

#print axioms ECPoints.Global.NorthBridge.Higher.det
#print axioms ECPoints.Global.NorthBridge.Higher.exists_frame
#print axioms ECPoints.Global.NorthBridge.Higher.first_value
#print axioms ECPoints.Global.NorthBridge.Higher.twist_apply
