import Bridge.CommonHistoryNear

/-!
# A fresh auxiliary character gives the exact old local conditions and a primitive pair
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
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


namespace Packet

variable {E χ place q r U η b odd} (a : Packet E χ place q r U η b odd)


open ECPoints.PowerLocal.Replacement
open ECPoints.Curve.Record
open Filter
local notation "N" => p.val ^ (k+1)
local notation "Y" => Multiplicative (ZMod (p.val ^ (k+1)))

variable {n : ℕ} {v w : Nat.Primes}
    {B : Finset Nat.Primes} {z : B → Multiplicative (ZMod (p.val ^ (k+1)))}
    {α β : ProfileChar p k}
    (A : ECPoints.PowerLocal.Replacement.Auxiliary E p k B z v α)
    (D : ECPoints.PowerLocal.Replacement.Auxiliary E p k B z w β)

include A in
theorem marked_active : ∃ i ∈ North.inertia v, reducedCharacter α (North.loc v i) ≠ 1 := by
  obtain ⟨g,hg,he⟩ := A.full (Multiplicative.ofAdd 1)
  refine ⟨g,hg,?_⟩
  rw [reducedCharacter, MonoidHom.comp_apply, he]
  intro h
  have hc := congrArg Multiplicative.toAdd h
  change ZMod.castHom (dvd_pow_self p.val (Nat.succ_ne_zero k)) (ZMod p.val) 1 = 0 at hc
  rw [map_one] at hc
  exact one_ne_zero hc

include A in
theorem marked_split : p.val ∣ v.val - 1 :=
  tame_split A.quiet.away _ (reducedCharacter_lc A.constant) (marked_active A)

include A in
theorem marked_nonzero : inertiaValue α v ≠ 0 :=
  inertia_nonzero α A.quiet.away A.constant (marked_active A)

include A D

omit A in
theorem pair_left (ne : v ≠ w) :
    inertiaValue (β/α) v = -inertiaValue α v := by
  rw [inertia_ratio, inertia_zero β (D.away v ne _ (North.tau_mem v)),zero_sub]

omit D in
theorem pair_right (ne : v ≠ w) :
    inertiaValue (β/α) w = inertiaValue β w := by
  rw [inertia_ratio, inertia_zero α (A.away w ne.symm _ (North.tau_mem w)),sub_zero]

theorem primitive (ne : v ≠ w) : PrimitivePair E (β/α) v w := by
  refine ⟨ne,A.quiet,D.quiet,D.constant.div A.constant,?_,?_,?_⟩
  · refine ⟨North.tau v,North.tau_mem v,fun h => ?_⟩
    have he : inertiaValue (β/α) v = 0 := congrArg Multiplicative.toAdd h
    rw [pair_left (α := α) D ne] at he
    exact neg_ne_zero.mpr (marked_nonzero A) he
  · refine ⟨North.tau w,North.tau_mem w,fun h => ?_⟩
    have he : inertiaValue (β/α) w = 0 := congrArg Multiplicative.toAdd h
    rw [pair_right (β := β) A ne] at he
    exact marked_nonzero D he
  · intro t h₁ h₂ i hi
    rw [MonoidHom.div_apply,D.away t h₂ i hi,A.away t h₁ i hi,div_one]

/-- Equality of the full local homomorphisms, including at the
coefficient prime whenever it is among the prescribed places. -/
theorem local_agreement (i : B) :
    β.comp (North.loc i.val) = α.comp (North.loc i.val) := by
  apply local_ext _ (D.constant.comp_continuous (North.continuous_loc i.val))
    (A.constant.comp_continuous (North.continuous_loc i.val))
  · intro g hg
    exact (D.away i.val (fun e => D.fresh (e ▸ i.property)) g hg).trans
      (A.away i.val (fun e => A.fresh (e ▸ i.property)) g hg).symm
  exact (D.value i).trans (A.value i).symm

theorem fixed (i : B) (g : North.GLoc i.val) : (β/α) (North.loc i.val g) = 1 :=
  div_eq_one.mpr (DFunLike.congr_fun (local_agreement A D i) g)

#print axioms primitive
#print axioms fixed

end Packet
end PairSchedule
end ECPoints.Conductor.HaarFinite
