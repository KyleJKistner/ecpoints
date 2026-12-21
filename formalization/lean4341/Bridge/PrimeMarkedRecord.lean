import Bridge.PrimeMarkedDirection
import Bridge.PrimeOldOrigin

/-!
# The arithmetic data of a marked switch

The original record supplies the residual tests even for conjugate
local embeddings. The refined record with the unramified digit carries
both normalized scalar values. This is the actual invariant argument
of the archived marked switch.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500
namespace ECPoints.Global.Prime.Excision.Marked
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ)
open Filter Topology
open scoped Classical
attribute [local instance] factInterp
variable {s t : Set Nat.Primes} {p : Nat.Primes}


open ECPoints.Global.NorthBridge Selmer.KummerAction
open Selmer.CochainLift Selmer.ActionSwitch
variable {Γ F : Type} [Field F] [Group Γ]
  {π : GKS (supQ s) →* Γ} {D : Roots (ZMod p) F} {L : Γ →* (F →+* F)}

open NumberField
namespace FieldModel
variable {q : Nat.Primes}

variable {M : Marks s} {old : Finset s}

namespace Packet
variable (P : Packet π p M old) (e : Embeddings)

open Selmer.Frobenius Selmer.ResidualRows
open ECPoints.Curve
open scoped ECPoints.Tate
variable {R W d : Type} [CommRing R] [StarRing R] [Algebra (ZMod p) R]
  [AddCommGroup W] [Module R W] {f : Translation.Form R W}
  {c : Cochain f Γ d} (hp : p ∈ s) (odd : 2 < p.val)
local notation "XX" => sources p e M π (Packet.onto P) (Packet.lc P)

theorem multiplier (scal : ∀ g, c.χ (π g) = algebraMap (ZMod p) R (character hp g)) :
    c.χ = P.roots.cyclo P.model.action (algebraMap (ZMod p) R) := by
  apply MonoidHom.ext
  intro a
  obtain ⟨g,rfl⟩ := P.onto a
  exact (scal g).trans (congrArg (algebraMap (ZMod p) R)
    (DFunLike.congr_fun (P.realize.line hp).symm g))

section Residue
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] [StarRing (ZMod p)]
  {f₀ : Translation.Form (ZMod p) (Leaf p)}
  {ν : GKS (supQ s) →* Module.End (ZMod p) (Leaf p)}
  (red : JetReduction c π f₀ ν)
  (atPrime : ∀ v : Nat.Primes, ν.comp (loc point s v) = localRep E p v)
  (quiet : ∀ v : s, selected M old v → Quiet E p v.val)

omit [StarRing (ZMod p)] in
include atPrime in
theorem silent (v : Nat.Primes) (h : Quiet E p v) (x : Leaf p)
    (hx : ν (loc e s v (North.frob v)) x = x) : x = 0 := by
  let a := NorthBridge.π s (NorthBridge.shift v (e v))
  have eh := loc_conj e s v (North.frob v)
  change loc e s v (North.frob v) = a⁻¹ * loc point s v (North.frob v) * a at eh
  have he : ν a x = 0 := by
    apply h.fixed
    rw [← atPrime]
    change ν (loc point s v (North.frob v)) (ν a x) = ν a x
    rw [← Module.End.mul_apply,← map_mul]
    have eq : loc point s v (North.frob v) * a = a * loc e s v (North.frob v) := by
      rw [eh,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]
    rw [eq,map_mul,Module.End.mul_apply,hx]
  have hz := congrArg (ν a⁻¹) he
  rwa [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply,map_zero] at hz

omit [StarRing (ZMod p)] in
include atPrime in
theorem inert (v : Nat.Primes) (h : Quiet E p v) (g : GQp v) (hg : g ∈ North.inertia v) :
    ν (loc e s v g) = 1 := by
  let a := NorthBridge.π s (NorthBridge.shift v (e v))
  have eh := loc_conj e s v g
  change loc e s v g = a⁻¹ * loc point s v g * a at eh
  have he : ν (loc point s v g) = 1 :=
    (DFunLike.congr_fun (atPrime v) g).trans (quiet_unramified E p h _ hg)
  rw [eh,map_mul,map_mul,he,mul_one,← map_mul,inv_mul_cancel,map_one]

def residue : Sources.Origin.Residue (X := XX) red old where
  fr v := (ν (loc e s v.val (North.frob v.val))).toAddMonoidHom
  action v _ w := red.act (loc e s v.val (North.frob v.val)) w
  silent v h := silent e E atPrime _ (quiet v h)
  inert v a ha w := by
    obtain ⟨g,hg,rfl⟩ := ha
    exact (red.act (loc e s v.val.val g) w).trans
      (LinearMap.congr_fun (inert e E atPrime _ (quiet v.val (Or.inl v.property)) _ hg) _)

end Residue

variable [Fintype s] [Finite Γ] [Finite W] [DecidableEq s]
  (eqχ : c.χ = P.roots.cyclo P.model.action (algebraMap (ZMod p) R))
  {V : Type} [AddCommGroup V] (r : KummerAction.Residual (quotientSites e M π) old c V)
  (fix : (P.marks e).fixed)

/-- The normalized arithmetic trace with the multiplier of the recording field. -/
abbrev trace :=
  Excision.shift e M (normalized e M hp odd) (P.realize.line hp)

def invariants :
    ((XX).record (c := c) (V := V) (P.marks e) eqχ r fix).Invariants (XX).joint (P.trace e hp odd) :=
  P.realize.invariants e M hp odd P.onto P.lc ((XX).record (c := c) (V := V) (P.marks e) eqχ r fix)
    (P.first_prime e) (P.second_prime e)

end Packet
end FieldModel
end ECPoints.Global.Prime.Excision.Marked

#print axioms ECPoints.Global.Prime.Excision.Marked.FieldModel.Packet.multiplier
#print axioms ECPoints.Global.Prime.Excision.Marked.FieldModel.Packet.residue
#print axioms ECPoints.Global.Prime.Excision.Marked.FieldModel.Packet.invariants
