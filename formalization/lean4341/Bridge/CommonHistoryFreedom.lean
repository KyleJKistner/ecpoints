import Bridge.CommonHistoryInertia

/-!
# All old-ring tuple values on the joint kernel, before choosing new primes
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


/-- Full abelian observations, e.g. the cyclotomic character to any
precision, may be appended without any requirement on the field degree. -/
abbrev extraKernel {B : Type*} [CommGroup B] (φ : North.GQ →* B) :=
  (Curve.joint E p ((priorSigns q r η).prod φ)).ker

namespace Packet

variable {E χ place q r U η b odd} (a : Packet E χ place q r U η b odd)


local notation "R" => OldRing p r q
local notation "T" => Subtype (· ∈ earlier r q)
local notation "ζ" => priorSigns q r η
local notation "J" => jointSubgroup E q r η
local notation "σ₀" => priorResidue q r p
open Selmer.Frobenius Selmer.Coprime
open Selmer.SwitchRing.Frame (form)

abbrev absolute := Primitive.inflate (a.W.table odd a.sites a.x.x) (π a.s)

theorem joint_trivial (u : J) : a.absolute.L u.val = 1 := a.old_trivial u

theorem standard_pair :
    (form R).pair (Pi.single 0 1) (Pi.single 1 1) = 1 := by
  simp [form]

theorem joint_sim (u : J) : a.absolute.χ u.val = 1 := by
  have h := a.absolute.sim u.val (Pi.single 0 1) (Pi.single 1 1)
  rw [a.joint_trivial u, Module.End.one_apply, Module.End.one_apply,
    standard_pair, mul_one] at h
  exact h.symm

theorem old_nilpotent :
    RingHom.ker (σ₀).toRingHom ^ (j-1+1) = ⊥ :=
  ReadRing.nilpotent (ZMod p.val) (T) (j-1)


variable {B : Type*} [CommGroup B] (φ : North.GQ →* B)

local notation "K₀" => extraKernel E q r η φ

theorem extra_le : K₀ ≤ J := by
  intro g hg
  have h := MonoidHom.mem_ker.mp hg
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.fst (congrArg Prod.snd h)
  exact MonoidHom.mem_ker.mpr (Prod.ext h₁ h₂)

theorem extra_observation (u : K₀) : φ u.val = 1 :=
  congrArg Prod.snd (congrArg Prod.snd (MonoidHom.mem_ker.mp u.property))

theorem extra_trivial (u : K₀) : a.absolute.L u.val = 1 :=
  a.joint_trivial ⟨u.val,extra_le φ u.property⟩

theorem extra_sim (u : K₀) : a.absolute.χ u.val = 1 :=
  a.joint_sim ⟨u.val,extra_le φ u.property⟩

/-- Conjugation by earlier inertia realizes every generator of the
truncated square-zero coefficient algebra. Together with the residual
basis this gives exact surjectivity over the old ring. -/
theorem joint_values (hi : (Curve.residual E p).IsIrreducible)
    (wit : InertiaWitnesses E η) :
    Function.Surjective (fun u : K₀ => a.absolute.x u.val) := by
  let c := a.absolute.restrict (K₀).subtype (a.extra_trivial φ) (a.extra_sim φ)
  let S := Set.range (fun i : T => 1 + variableAt (ZMod p.val) (T) (j-1) i)
  have generate : Subring.closure S = ⊤ := by
    simpa only [map_one, one_mul] using
      scaled_generate p (j-1) (fun _ : T => 1) (fun _ => one_ne_zero)
  have move : ∀ s ∈ S, ∀ u, ∃ v, c.x v = s • c.x u := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨g,hg⟩ := a.old_generators wit i
    exact scalar_action (Curve.residual E p).asGroupHom ((ζ).prod φ) a.absolute (a.extra_trivial φ) _ g hg
  change Function.Surjective c.x
  apply c.lift_joint (scalar_stable c S generate move) (n := j-1+1)
    (I := RingHom.ker (σ₀).toRingHom)
    ((old_nilpotent (p := p) (q := q) (r := r)).trans Ideal.zero_eq_bot.symm)
  intro y
  obtain ⟨u, hu⟩ := a.residual_values hi ((ζ).prod φ) (fun i => Prefix.reduce σ₀ (y i))
  refine ⟨u, tuple_error _ fun i => Prefix.kernel σ₀ _ ?_⟩
  rw [Pi.sub_apply, map_sub, sub_eq_zero]
  exact (hu i).symm

#print axioms joint_values

end Packet
end PairSchedule
end ECPoints.Conductor.HaarFinite
