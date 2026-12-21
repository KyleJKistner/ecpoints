import Bridge.CommonHistoryIndependent

/-!
# The exposed earlier inertia supplies every scalar generator
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8700
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite

open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits.XL Reef North
open ECPoints.Global.Arithmetic (supQ)
open ECPoints.Global ECPoints.Global.NorthBridge ECPoints.Curve
open Selmer Selmer.Primitive Selmer.SwitchRing ReadRing DualNumber TrivSqZeroExt ResidualRows Matrix
open scoped Classical Fin.CommRing ECPoints.Tate


open ECPoints.Global.Prime.Excision
open Selmer.SwitchRing.Frame (Two)
open ECPoints.Global.RelativeVariety Residues ECPoints.PrimePowerSwitch
open Selmer.SwitchRing.Frame.Arithmetic
open CommonHistory
open scoped Topology

namespace PairSchedule

attribute [local instance] arrayStar ReadRing.finite ReadRing.module_finite

variable {p : Nat.Primes} {k j l d : ℕ} {I : Type}
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (χ : ProfileChar p k)
    (place : Fin j × Fin l ↪ I) (q : Fin j × Fin l) (r : Fin j × Fin l → ℕ)
    (U : Finset Nat.Primes) (η : ↥(earlier r q) → ProfileChar p k)
    (b : Module.Basis (Fin d) (ZMod p) (Higher.tupleSel E p k (decode p k χ)))
    (odd : 2 < p.val)


abbrev priorSigns :=
  ν (fun i => (fieldReduction p k).toAddMonoidHom.comp (decode p k (η i)))

abbrev jointSubgroup := (Curve.joint E p (priorSigns q r η)).ker

namespace Packet

variable {E χ place q r U η b odd} (a : Packet E χ place q r U η b odd)


local notation "R" => OldRing p r q
local notation "T" => Subtype (· ∈ earlier r q)
local notation "ζ" => priorSigns q r η

theorem old_scalar (g : North.GQ) (hg : Curve.residual E p g = 1) (x : Two → R) :
    a.W.β (π a.s g) x = priorWeight q r p k η g • x := by
  rw [a.W.old, Prefix.apply, hg, LinearMap.toMatrix'_one]
  simp

theorem old_trivial (u : jointSubgroup E q r η) : a.W.β (π a.s u.val) = 1 := by
  have h := MonoidHom.mem_ker.mp u.property
  have hu : (Curve.residual E p).asGroupHom u.val = 1 := congrArg Prod.fst h
  have hz : ζ u.val = 1 := congrArg Prod.snd h
  apply LinearMap.ext
  intro x
  rw [a.old_scalar u.val (congrArg Units.val hu), priorWeight, MonoidHom.comp_apply,
    show ν _ u.val = 1 from hz, map_one, one_smul]
  rfl

theorem signs_at (i : T) (g : North.GQ)
    (hi : η i g = Multiplicative.ofAdd 1)
    (hj : ∀ t, t ≠ i → η t g = 1) : ζ g⁻¹ = Multiplicative.ofAdd (Pi.single i 1) := by
  rw [map_inv]
  apply Multiplicative.toAdd.injective
  funext t
  change -(-(fieldReduction p k ((coord p k).symm (η t g).toAdd))) = (Pi.single i 1 : T → Fin p.val) t
  rw [neg_neg]
  by_cases h : t = i
  · subst t
    rw [hi,Pi.single_eq_same]
    exact (congrArg (fieldReduction p k) (map_one (coord p k).symm)).trans (map_one _)
  · rw [hj t h,Pi.single_eq_of_ne h]
    exact (congrArg (fieldReduction p k) (map_zero (coord p k).symm)).trans (map_zero _)

theorem old_generators (wit : InertiaWitnesses E η) (i : T) :
    ∃ g : North.GQ, ∀ x : Two → R,
      a.W.β (π a.s g) x = (1 + variableAt (ZMod p.val) (T) (j-1) i) • x := by
  obtain ⟨v,hv,g,hg,hi,hj⟩ := wit i
  have hu := Record.residual_unram E p v hv.away hv.good ((North.inertia v).inv_mem hg)
  rw [map_inv] at hu
  refine ⟨(North.loc v g)⁻¹, fun x => ?_⟩
  rw [a.old_scalar _ hu, priorWeight, MonoidHom.comp_apply,
    show ν _ _ = _ from signs_at i (North.loc v g) hi hj, prefix_gen]

#print axioms old_generators

end Packet
end PairSchedule
end ECPoints.Conductor.HaarFinite
