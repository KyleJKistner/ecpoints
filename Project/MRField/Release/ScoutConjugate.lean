import MRField.Release.ScoutInertia
import OAI.NumberTheory.Transcendence.Arith.GalLift

/-!
# The normalized coordinate commutes with change of place

Use the absolute Kummer value before restricting to an inertia group.
The cyclotomic factor is already present on the value of the character.
There is no need to compare chosen generators of two inertia groups.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
namespace MRScout.Residual
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.LocalCoh Arith.Idele
open ECPoints.Global ECPoints.Global.Procyclic ECPoints.Global.Procyclic.Defect
open Selmer Selmer.Primitive Selmer.Bar Filter Topology Function Module
open Multiplicative NumberField
open scoped Classical

variable {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
    {S U : Set (FinPlace K)} {s : Set Nat.Primes}
local notation "k" => ZMod p
local notation "π" => QuotientGroup.mk' (ramKernel U)
local notation "V" => Detection.support K s

variable (fix : ∀ g, tateLine K p g = 1)
    {σ : GQ} {e : K ≃+* K} (lift : GalLift σ e.toRingHom)

include fix lift in
theorem transported (a : Kˣ) (g : GK K) :
    Kummer.cocycle p (Units.map e.toRingHom.toMonoidHom a) g =
      (modCyc p σ).val * Kummer.cocycle p a (lift.pull g) := by
  obtain ⟨ζ,hζ⟩ := Detection.primitive fix
  let r := CFT.Kummer.root p a
  have pow : (σ r)^p = inclQbar K (Units.map e.toRingHom.toMonoidHom a) := by
    rw [← map_pow,show r^p = inclQbar K a from CFT.Kummer.root_pow a]
    exact (lift a).symm
  apply injective_tateChar p
  rw [Kummer.char_eq,← gal_tateChar,Kummer.char_eq,CFT.Kummer.value_eq hζ g pow,
    CFT.Kummer.value,map_div₀]
  change g.val (σ r) / σ r = σ ((σ⁻¹ * g.val * σ) r) / σ r
  rw [← AlgEquiv.mul_apply,← AlgEquiv.mul_apply,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]

theorem valuation_turn (e : K ≃+* K) (v : FinPlace K) (a : Kˣ) :
    valuation v (Units.map e.toRingHom.toMonoidHom a) =
    valuation (v.comap e.toRingHom) a := by
  rw [valuation_map,FinPlace.relE_equiv, Nat.cast_one,one_mul]

variable (hp : (⟨p,Fact.out⟩ : Nat.Primes) ∈ s)

include hp in
theorem as_valuation (z : Characters p U) (a : Kˣ)
    (hz : ∀ g : GK K, z.val (π g) = Kummer.cocycle p a g)
    (v : (U \ V : Set (FinPlace K))) :
    Inertia.record p V U z v = valuation v.val a := by
  change z.val (π (probe p v.val)) / _ = _
  rw [hz,cocycle_tame (Detection.away hp _ v.property.2) a (probe_mem p _),
    mul_div_cancel_right₀ _ (probe_ne p _)]

end MRScout.Residual
#print axioms MRScout.Residual.transported
#print axioms MRScout.Residual.valuation_turn
#print axioms MRScout.Residual.as_valuation
