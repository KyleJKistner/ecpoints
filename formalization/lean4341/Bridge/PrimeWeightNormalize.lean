import Bridge.PrimeWeightNorth
import Bridge.PrimeMarkedRecord

/-!
# Canonical normalized readings for the weighted comparison

The Kummer cocycles and the infinitely many local elements in their
domains are unchanged. The original arithmetic trace normalizes the
two canonical readings separately.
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
variable (P : Packet π p M old) (hp : p ∈ s) (odd : 2 < p.val)
  [Fintype s] [Finite Γ]

local notation "XX" => sources p point M π P.onto P.lc
local notation "AA" => LocalQuotient.sites (quotientSites point M π) (localSource p point M π P.lc)

omit [Fintype s] [Finite Γ] in
private theorem unit_value {v : s} {n : ℕ} (h : n = v.val.val)
    {hn : (n : P.model.K) ≠ 0} :
    Brauer.ord v.val
      (Brauer.units (P.realize.embedding point v) (Units.mk0 (n : P.model.K) hn)) = 1 := by
  subst n
  exact Brauer.uniform _

omit [Finite Γ] in
theorem normalize (v : s) (hv : selected M old v)
    (x : Cyclotomic.Mark P.roots P.model.action (AA) v)
    (hq : x.q = v.val.val) :
    Cyclotomic.Pair.Normalized (XX).joint (P.trace point hp odd) x := by
  let I := P.realize.invariant point M hp odd (XX).joint rfl v
    ((IsLocallyConstant.iff_eventually_eq _).mpr ((XX).ll v)) rfl
    (fun g hg => Subgroup.mem_map.mpr ⟨g,hg,rfl⟩) (P.split v hv)
  exact MarkedCarry.value x.site x.radical x.y (XX).joint (P.trace point hp odd)
    I (P.unit_value hq)

theorem normalized_first :
    Cyclotomic.Pair.Normalized (XX).joint (P.trace point hp odd)
      (Weight.pair (XX) (P.marks point)).first :=
  P.normalize hp odd _ (Or.inr (Or.inl rfl)) _ (P.first_prime point)

theorem normalized_second :
    Cyclotomic.Pair.Normalized (XX).joint (P.trace point hp odd)
      (Weight.pair (XX) (P.marks point)).second :=
  P.normalize hp odd _ (Or.inr (Or.inr rfl)) _ (P.second_prime point)

end Packet
end FieldModel
end ECPoints.Global.Prime.Excision.Marked
#print axioms ECPoints.Global.Prime.Excision.Marked.FieldModel.Packet.normalized_first
#print axioms ECPoints.Global.Prime.Excision.Marked.FieldModel.Packet.normalized_second
