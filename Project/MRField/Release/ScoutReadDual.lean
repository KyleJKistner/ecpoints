import MRField.Release.ScoutFixedList
import MRField.Release.ScoutTurnCharacter
import MRField.Release.MRScout.Descent

/-!
# A family of actual homomorphisms on the splitting subgroup

Use the scalar coordinate space of the splitting field directly.
Finite-dimensionality of H over the prime field gives simultaneous
local constancy of all its coordinates.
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

variable {H Y : Type} [AddCommGroup H] [Module (ZMod p) H]
    [AddCommGroup Y] [Module (ZMod p) Y]
    (b : Y →ₗ[ZMod p] H →ₗ[ZMod p] Characters p U)
local notation "D" => Dual k H
local notation "L" => (H →ₗ[k] Characters p U)

def eval (u : GK K) : L →ₗ[k] D where
  toFun z :=
    { toFun := fun x => (z x).val (π u)
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun c x => by rw [map_smul]; rfl }
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

theorem eval_add (z : L) (u v : GK K) :
    eval (p := p) (U := U) (u*v) z = eval u z + eval v z := by
  apply LinearMap.ext
  intro x
  change (z x).val (π (u*v)) = (z x).val (π u) + (z x).val (π v)
  rw [map_mul,add_comm]
  exact (z x).property.2 _ _

theorem eval_faithful (z : L) (hz : ∀ u, eval u z = 0) : z = 0 := by
  apply LinearMap.ext
  intro x
  apply ext_char
  intro u
  exact DFunLike.congr_fun (hz u) x

theorem eval_lc [FiniteDimensional k H] (z : L) :
    IsLocallyConstant fun u => eval u z := by
  have : Finite H := Module.finite_of_finite k
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro u
  have one (x : H) : ∀ᶠ v in 𝓝 u, (z x).val (π v) = (z x).val (π u) :=
    (IsLocallyConstant.iff_eventually_eq _).mp
      ((z x).property.1.comp_continuous QuotientGroup.continuous_mk) u
  filter_upwards [eventually_all.mpr one] with v hv
  exact LinearMap.ext hv

variable {B : IntermediateField ℚ ℂ} (h : B ≤ K)

def sectionValue (g : GK B) : Y →ₗ[k] D :=
  if hg : g.val ∈ GK K then (eval ⟨g.val,hg⟩).comp b else 0

theorem sectionValue_on (g : GK B) (hg : g.val ∈ GK K) (y : Y) :
    sectionValue b g y = eval ⟨g.val,hg⟩ (b y) := by
  rw [sectionValue,dite_eq_left hg]
  rfl

theorem sectionValue_incl (u : GK K) (y : Y) :
    sectionValue b (inclusion_GK h u) y = eval u (b y) :=
  sectionValue_on b _ u.property y

theorem sectionValue_add (g t : GK B) (hg : g.val ∈ GK K) (ht : t.val ∈ GK K) (y : Y) :
    sectionValue b (g*t) y = sectionValue b g y + sectionValue b t y := by
  rw [sectionValue_on b g hg,sectionValue_on b t ht,
    sectionValue_on b _ (Subgroup.mul_mem _ hg ht)]
  exact eval_add _ ⟨g.val,hg⟩ ⟨t.val,ht⟩

end MRScout.Residual
#print axioms MRScout.Residual.eval
#print axioms MRScout.Residual.eval_add
#print axioms MRScout.Residual.eval_faithful
#print axioms MRScout.Residual.eval_lc
#print axioms MRScout.Residual.sectionValue
#print axioms MRScout.Residual.sectionValue_on
#print axioms MRScout.Residual.sectionValue_incl
#print axioms MRScout.Residual.sectionValue_add
