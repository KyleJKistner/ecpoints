import Bridge.ProcyclicPrimaryEquiv

/-!
# The signed specialization on the full geometric primary group

The absolute action on zero-sum tuples uses pullback by the inverse
permutation. Pulling a quotient character to the absolute group agrees
with the switched action on the family's divisible module.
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

section Absolute
variable (E : WeierstrassCurve ℚ) (p : Nat.Primes) {s : Set Nat.Primes}
  (ξ : Additive North.GQ →+ Fin p.val)

noncomputable abbrev pullCharacter (η : Additive (GKS (supQ s)) →+ Fin p.val) :
    Additive North.GQ →+ Fin p.val :=
  η.comp (MonoidHom.toAdditive (π s))

noncomputable abbrev absoluteTwist :
    North.GQ →* AddMonoid.End (absoluteTuples E p) :=
  Twist.action (Tate.act E) ξ

local notation "τ" => absoluteTwist E p ξ

noncomputable def absoluteAction :
    North.GQ →* AddMonoid.End (absolutePrimary E p) where
  toFun g := (((τ) g).comp (absolutePrimary E p).subtype).codRestrict _ (fun x => by
    obtain ⟨n,h⟩ := x.property
    exact ⟨n, (map_nsmul ((τ) g) (p.val ^ n) x.val).symm.trans
      ((congrArg ((τ) g) h).trans (map_zero _))⟩)
  map_one' := AddMonoidHom.ext fun x => Subtype.ext
    (show (τ) 1 x.val = x.val from by rw [map_one]; rfl)
  map_mul' g h := AddMonoidHom.ext fun x => Subtype.ext
    (show (τ) (g*h) x.val = (τ) g ((τ) h x.val) from by rw [map_mul]; rfl)

theorem absolute_action_val (g : North.GQ) (x : absolutePrimary E p) :
    (absoluteAction E p ξ g x).val = (τ) g x.val := rfl

end Absolute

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

noncomputable abbrev switched : GKS (supQ s) →* Module.End J (V₀) :=
  (geometricLayers (c₀) (atLevel C (A₀) (ν ψ) m) (atResidue C (A₀))).twisted
    (character C.root e)

local notation "L₀" => switched E p hp good C complete χ lc ψ e m

theorem switched_val (g : GKS (supQ s)) (x : V₀) :
    ((L₀) g x).val = twist E p hp good C complete (η₀) g x.val := by
  let := tupleModule C (D₀).prime (P)
  let U := tupleModel C (D₀).prime (P)
  exact point_total (U.plain (D₀) complete) χ lc ψ e (A₀) (u) (ρ₀) m g x

theorem switched_coordinate (g : North.GQ) (x : V₀) (i : Fin p.val) :
    ((b₀) ((L₀) (π s g) x)).val.val i =
      Tate.act E g (((b₀) x).val.val (i - (η₀) (.ofMul (π s g)))) := by
  rw [primary_apply,primary_apply,switched_val,twist_apply,geomAction_val]

theorem switched_absolute (g : North.GQ) (x : V₀) :
    (b₀) ((L₀) (π s g) x) = absoluteAction E p (ξ₀) g ((b₀) x) :=
  Subtype.ext (Subtype.ext (funext (switched_coordinate E p hp good C complete χ lc ψ e m g x)))

theorem switched_local (q : Nat.Primes) (g : North.GLoc q) (x : V₀) :
    localMap E p q s ((L₀) (Prime.loc point s q g) x).val =
      Twist.localU E p q (localChar p (η₀) q) g (localMap E p q s x.val) := by
  rw [switched_val,localMap_act]


/-- On any transitive orbit realizing the inflated total character,
the action really is pullback by the inverse permutation. -/
theorem switched_orbit {Y : Type*} [Fintype Y] [MulAction North.GQ Y] (y₀ : Y)
    (trans : ∀ y, ∃ g : North.GQ, g • y₀ = y)
    (stable : ∀ g : North.GQ, g • y₀ = y₀ ↔ (ξ₀) (.ofMul g) = 0)
    (onto : Surjective (ξ₀)) (g : North.GQ) (x : V₀) :
    let k := orbitIndex (ξ₀) y₀ trans stable onto
    (orbitTuples (Tate.Geom E) k).symm ((b₀) ((L₀) (π s g) x)).val =
      orbitAction Y (Tate.act E) g ((orbitTuples (Tate.Geom E) k).symm ((b₀) x).val) := by
  intro k
  apply Subtype.ext
  funext y
  change ((b₀) ((L₀) (π s g) x)).val.val (k y) =
    Tate.act E g (((b₀) x).val.val (k (g⁻¹ • y)))
  rw [show k (g⁻¹ • y) = k y - (ξ₀) (.ofMul g) from
    orbitIndex_inverse (ξ₀) y₀ trans stable onto g y]
  exact switched_coordinate E p hp good C complete χ lc ψ e m g x (k y)

end ECPoints.Global.NorthBridge.Signed

#print axioms ECPoints.Global.NorthBridge.Signed.switched_val
#print axioms ECPoints.Global.NorthBridge.Signed.switched_coordinate
#print axioms ECPoints.Global.NorthBridge.Signed.switched_absolute
#print axioms ECPoints.Global.NorthBridge.Signed.switched_local
#print axioms ECPoints.Global.NorthBridge.Signed.switched_orbit
