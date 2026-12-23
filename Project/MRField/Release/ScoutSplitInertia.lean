import MRField.Release.Bridge.CyclicInvariant
import MRField.Release.Bridge.KummerMatch

/-!
# A zero local valuation kills the restriction to inertia

An arbitrary local Tate cocycle has a Kummer representative. If its
valuation vanishes modulo p, compare the witness with a power of the
uniformizer having the same norm. This works for any mark away from p.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
namespace MRScout.Residual
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.LocalCoh
open ECPoints.Global ECPoints.Global.Cyclic ECPoints.Global.LocalCyclic
open Selmer Selmer.Primitive Selmer.Bar Selmer.ScalarRealization
open Filter Topology Function Module Multiplicative
open scoped Classical

variable {K : IntermediateField ℚ ℂ} [NumberField K] {p ℓ : ℕ}
    [Fact p.Prime] [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)
local notation "G" => localGal K ι
local notation "k" => ZMod p
local notation "ψ" => MonoidHom.comp (tateLine K p) (resK K ι)
local notation "v" => finPlace K ι
local notation "B" => base K p ι
local notation "Q" => (Qpbar ℓ)ˣ
local notation "M" => (Place.Completion (Place.fin (finPlace K ι)))ˣ
local notation "δ" => localDegreeMod K ι p

open Arith.CFT.Kummer

theorem divisible_inertia (away : ¬ℓ ∣ p)
    (a : M) (zero : ((v).ord a : k) = 0)
    (x : Q) (hx : x^p = embedUnit K ι a)
    (i : G) (hi : i.val ∈ inertia ℓ) :
    i.val x.val / x.val = 1 := by
  obtain ⟨t,ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zero
  let b : M := (v).uniformizer ^ t
  let y := embedUnit K ι b
  have hx' : x.val^p = localMap K ι a.val :=
    (Units.val_pow_eq_pow_val x p).symm.trans (congrArg Units.val hx)
  have nx : x.val^p ∈ localField K ι := by
    rw [hx']
    exact (mem_localField K ι).mpr (fun _ hg => fix_localMap ι a.val hg)
  have ny : y.val ∈ localField K ι :=
    (mem_localField K ι).mpr (fun _ hg => fix_localMap ι b.val hg)
  have eq : ‖x.val^p‖ = ‖y.val^p‖ := by
    have ey : y.val^p = localMap K ι (b^p).val := by
      rw [← Units.val_pow_eq_pow_val]
      exact congrArg Units.val (map_pow (embedUnit K ι) b p).symm
    rw [hx',ey,norm_localMap,norm_localMap,(v).norm_eq,(v).norm_eq,ht,(v).ord_pow]
    simp [b,(v).ord_zpow,(v).ord_uniformizer]
  rw [ECPoints.Global.Kummer.local_ratio ι away i hi x.ne_zero y.ne_zero nx (pow_mem ny p) eq,
    (mem_localField K ι).mp ny i.val i.property,div_self y.ne_zero]

theorem kills_inertia (away : ¬ℓ ∣ p) {a : M} {z : Z (B).T}
    (rep : Represents ι a z) (zero : ((v).ord a : k) = 0)
    (i : G) (hi : i.val ∈ inertia ℓ) : z.val i = 0 := by
  obtain ⟨x,hx,eq⟩ := rep
  apply injective_tateChar p
  apply ι.injective
  have e : ι (tateChar p (z.val i)) = i.val x.val / x.val :=
    (congrArg Units.val (eq i)).trans (Units.val_div_eq_div_val ((B).act i x) x)
  rw [e,divisible_inertia ι away a zero x hx i hi]
  simp

end MRScout.Residual
#print axioms MRScout.Residual.divisible_inertia
#print axioms MRScout.Residual.kills_inertia
