import MRField.Release.ScoutResidualOff

/-!
# An unramified additive reading is determined by Frobenius

Use the lift from the profinite integers and continuity, including
when the coefficient space has dimension greater than one.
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

variable {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (f : localGal K ι → V) (lc : IsLocallyConstant f)
    (add : ∀ g t, f (g*t) = f g + f t)

omit [NumberField K] in
include lc add in
theorem along_degree (g : G) (z : ZHat) :
    f (ZHat.pow g z) = ZHat.mod p z • f g := by
  let _ : TopologicalSpace V := ⊥
  let _ : DiscreteTopology V := ⟨rfl⟩
  have hc : Continuous (fun a : ZHat => ZHat.pow g a) :=
    ZHat.continuous_pow.comp (continuous_const.prodMk continuous_id')
  have hf : Continuous f := (IsLocallyConstant.iff_continuous _).mp lc
  have hu : Continuous (fun a : k => a • f g) := continuous_of_discreteTopology
  refine ZHat.denseRange_natCast.induction_on z
    (isClosed_eq (hf.comp hc) (hu.comp (ZHat.continuous_mod p))) ?_
  intro n
  rw [ZHat.pow_natCast,map_natCast,Nat.cast_smul_eq_nsmul]
  induction n with
  | zero =>
    have h := add 1 1
    rw [one_mul] at h
    rw [pow_zero,zero_smul]
    exact add_left_cancel ((add_zero _).trans h).symm
  | succ n ih => rw [pow_succ,add,ih,add_smul,one_smul]

include lc add in
theorem unramified_value (off : ∀ i : G, i.val ∈ inertia ℓ → f i = 0)
    {F : G} (fr : IsGeoFrob F.val (resCard K ι)) (t : G) :
    f t = (δ t).toAdd • f F⁻¹ := by
  let z := (localDegree K ι t).toAdd
  let u := ZHat.pow F⁻¹ z
  have eq : localDegree K ι u = localDegree K ι t := fr.localDegree_pow z
  have em : (u⁻¹*t).val ∈ inertia ℓ := by
    apply (localDegree_eq_one K ι).mp
    rw [map_mul,map_inv,eq,inv_mul_cancel]
  have e := add u (u⁻¹*t)
  rw [mul_inv_cancel_left,off _ em,add_zero] at e
  exact e.trans (along_degree (p := p) ι f lc add F⁻¹ z)

end MRScout.Residual
#print axioms MRScout.Residual.along_degree
#print axioms MRScout.Residual.unramified_value
