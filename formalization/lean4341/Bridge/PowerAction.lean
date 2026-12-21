import Bridge.PowerPrimary
import Bridge.PowerGeom
import Bridge.RelativeTransport

/-!
# The specialized Galois action including the sign

Each specialization is the twist by the sum of the characters.
The absolute representation uses the same action at every place
after restricting the scalars to ℤ.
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
open Selmer.SwitchRing.Frame.Arithmetic (TateData baseline ν total)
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
local notation "M₀" => tupleOrder (C) (D₀) (N₀) K.primitive (P)
local notation "rot" => tupleOrder_spec (C) (D₀) (N₀) K.primitive
local notation "plain₀" => plain (C) (D₀) (N₀) K.primitive K.complete (rot)
local notation "f" => coefficient (D₀) (C) K.complete

local notation "D" => data E p a hp good K χ lc
local notation "A₀" => matrix E p a hp good K χ
local notation "dᵤ" => multiplier E p a hp good K
local notation "u" => frame E p a hp good K χ lc
local notation "ρ₀" => act E p a hp good K χ lc

open Filter Boundary ContinuousFibre Normalize
open scoped Classical


open OAI.NumberTheory.RankCircuits.XL
open ECPoints.RelativeTwist (kernel Tuples translate toTuple primitiveEquiv)
open Tower FibreSubgroup
open scoped Fin.CommRing ECPoints.Tate

local notation "B" => kernel (pow_succ p.val a)
local notation "T₀" => RelativeTwist.torsion (B) E p
local notation "I" => Iff.mpr (Nat.irreducible_iff_nat_prime p.val) p.property

local notation "W₀" => signedTower E p a hp good K χ lc
local notation "c₀" => signedCompatible E p a hp good K χ lc
local notation "V₀" => signedGroup E p a hp good K χ lc
local notation "b₀" => primaryEquiv E p a hp good K χ lc

variable {ι : Type} [Fintype ι]
  (ψ : ι → Additive (GKS (supQ s)) →+ Fin (p.val^(a+1)))
  (e : ι → Fin (p.val^(a+1))) (m : ℕ)

local notation "η₀" => total χ ψ e
local notation "A₁" => atLevel (C) (A₀) (ν ψ) m
local notation "A₂" => atResidue (C) (A₀)
local notation "Δ" => geometricLayers (c₀) (A₁) (A₂)

abbrev pulled : Additive North.GQ →+ Fin (nS) :=
  (η₀).comp (MonoidHom.toAdditive (π s))

abbrev switched : GKS (supQ s) →* Module.End K.A (V₀) :=
  (Δ).twisted (character (C).root e)

local notation "H₀" => switched E p a hp good K χ lc ψ e m
local notation "ξ₀" => pulled p a χ ψ e
local notation "H₁" => MonoidHom.comp (H₀) (π s)
local notation "H₂" => RelativeTwist.rep (B) E p (ξ₀)

theorem switched_val (g : R) (x : V₀) :
    ((H₀) g x).val = twist E p a hp good K (η₀) g x.val := by
  let := M₀
  exact PrimePowerSwitch.point_total (plain₀) χ lc ψ e (A₀) (u) (ρ₀) m g x

theorem switched_coordinate (g : North.GQ) (x : V₀) (i : Fin (nS)) :
    ((b₀) ((H₁) g x)).val.val i =
      Tate.act E g (((b₀) x).val.val (i - (ξ₀) (.ofMul g))) := by
  rw [MonoidHom.comp_apply,primary_apply,primary_apply,switched_val,twist_apply,geomAction_val]
  rfl

theorem switched_absolute (g : North.GQ) (x : V₀) :
    (b₀) ((H₁) g x) = (H₂) g ((b₀) x) := by
  apply Subtype.ext
  apply Subtype.ext
  funext i
  rw [switched_coordinate,RelativeTwist.rep_val,RelativeTwist.action_apply]


variable (q : Nat.Primes)
local notation "j" => Prime.loc NorthBridge.point s q
local notation "ξ" => localChar p a (η₀) q
local notation "U" => RelativeTwist.action (B) (Curve.localAction E q) (ξ)
local notation "ι₀" => localization E p a q s
local notation "μ" => MonoidHom.comp (H₀) (j)

theorem switched_local (g : North.GLoc q) (x : V₀) :
    (ι₀) ((H₀) ((j) g) x).val = (U) g ((ι₀) x.val) := by
  rw [switched_val,localization_act]

def towerEmbedding : Embedding (μ) (U) where
  i := (ι₀).comp (V₀).subtype
  injective := (localization_injective E p a q s).comp Subtype.val_injective
  act := switched_local E p a hp good K χ lc ψ e m q

theorem primary_local (x : V₀) :
    RelativeTwist.atPlace (B) E q ((b₀) x).val = (ι₀) x.val := rfl

omit [E.IsElliptic] in
theorem pulled_local : RelativeTwist.localAction (B) E (ξ₀) q = (U) := by
  have he : RelativeTwist.localChar (ξ₀) q = (ξ) := by
    apply AddMonoidHom.ext
    intro g
    exact congrArg (fun h => (η₀) (.ofMul h)) (loc_square s q g.toMul)
  rw [RelativeTwist.localAction,he]

end ECPoints.Global.NorthBridge.Higher

#print axioms ECPoints.Global.NorthBridge.Higher.switched_absolute
#print axioms ECPoints.Global.NorthBridge.Higher.switched_local
#print axioms ECPoints.Global.NorthBridge.Higher.pulled_local
