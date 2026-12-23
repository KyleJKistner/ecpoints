import MRField.Release.ScoutTurnCharacter

/-!
# Transport the valuation family

A Γ-invariant prescription for scalar valuations is the only
equivariance input. The formula is on actual restricted characters.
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
    (hp : (⟨p,Fact.out⟩ : Nat.Primes) ∈ s) (base_in : Detection.support K s ⊆ U)
    {σ : GQ} {e : K ≃+* K} (lift : GalLift σ e.toRingHom)
    (stable : ∀ v : FinPlace K, v.comap e.toRingHom ∈ U ↔ v ∈ U)

theorem coordinate (z : Characters p U) (v w : (U \ V : Set (FinPlace K)))
    (eq : w.val.comap e.toRingHom = v.val) :
    Inertia.record p V U (twist fix hp base_in lift stable z) w =
    Inertia.record p V U z v := by
  obtain ⟨a,h⟩ := character_kummer fix z
  have he : ∀ g : GK K, (twist fix hp base_in lift stable z).val (π g) =
      Kummer.cocycle p (Units.map e.toRingHom.toMonoidHom a) g := by
    intro g
    rw [twist_apply,h,transported fix lift]
  rw [as_valuation hp _ _ he, as_valuation hp _ _ h, valuation_turn, eq]

variable {H : Type} [AddCommGroup H] [Module (ZMod p) H]
    (α : H →ₗ[ZMod p] H)

def act : Module.End k (H →ₗ[k] Characters p U) :=
  ((twist fix hp base_in lift stable).compRight k).comp
    ({ toFun := fun z : H →ₗ[k] Characters p U => z.comp α
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Module.End k (H →ₗ[k] Characters p U))

theorem act_apply (z : H →ₗ[k] Characters p U) (x : H) (g : GK K) :
    (act fix hp base_in lift stable α z x).val (π g) =
      (modCyc p σ).val * (z (α x)).val (π (lift.pull g)) :=
  twist_apply fix hp base_in lift stable (z (α x)) g

theorem respects (z : H →ₗ[k] Characters p U)
    (T : H →ₗ[k] ((U \ V : Set (FinPlace K)) → k))
    (perm : ∀ w : (U \ V : Set (FinPlace K)), ∃ v : (U \ V : Set (FinPlace K)),
      w.val.comap e.toRingHom = v.val ∧ ∀ x, T (α x) v = T x w)
    (hz : (Inertia.record p V U).comp z = T) :
    (Inertia.record p V U).comp (act fix hp base_in lift stable α z) = T := by
  apply LinearMap.ext
  intro x
  funext w
  obtain ⟨v,eq,ht⟩ := perm w
  change Inertia.record p V U (twist fix hp base_in lift stable (z (α x))) w = T x w
  rw [coordinate fix hp base_in lift stable _ v w eq]
  exact (congrFun (DFunLike.congr_fun hz (α x)) v).trans (ht x)

end MRScout.Residual
#print axioms MRScout.Residual.coordinate
#print axioms MRScout.Residual.act
#print axioms MRScout.Residual.act_apply
#print axioms MRScout.Residual.respects
