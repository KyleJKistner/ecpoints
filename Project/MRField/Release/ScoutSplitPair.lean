import MRField.Release.ScoutSplitDegree
import MRField.Release.ScoutSplitSymbol
import MRField.Release.ScoutResidualPair

/-!
# A Frobenius reading annihilates the new inertia values

At a split prime the Tate line and the coefficient representation
are trivial on the local group. Evaluate the scalar degree symbol
on the single functional given by arithmetic Frobenius.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
namespace MRScout.Residual
open OAI.NumberTheory.Transcendence Arith Arith.Local
open ECPoints.Global ECPoints.Global.Procyclic ECPoints.Global.Cyclic
open Selmer Selmer.Primitive Selmer.Bar Selmer.ScalarRealization Filter Topology Function Module
open scoped Classical

variable {B : IntermediateField ℚ ℂ} [NumberField B] {p : ℕ} [Fact p.Prime]
    {H : Type} [AddCommGroup H] [Module (ZMod p) H]
    (a : GK B →* H ≃ₗ[ZMod p] H)
local notation "k" => ZMod p
local notation "D" => Dual k H
local notation "χ₀" => tateLine B p
local notation "id₀" => MonoidHom.id (GK B)

variable (v : Point)
local notation "G" => localGal B (Sigma.snd v)
local notation "π₁" => resK B (Sigma.snd v)
local notation "ψ" => MonoidHom.comp (tateLine B p) (resK B (Sigma.snd v))
local notation "δ" => localDegreeMod B (Sigma.snd v) p

variable (split : ∀ g ∈ decompAt B v.2, a g = 1)
    (cycl : ∀ g ∈ decompAt B v.2, tateLine B p g = 1)
    {y : GK B → Dual (ZMod p) H} (hy : law (MonoidHom.id (GK B)) a y)

omit [NumberField B] in
include split cycl hy in
theorem local_add (g t : G) :
    y (π₁ (g*t)) = y (π₁ g) + y (π₁ t) := by
  rw [map_mul,hy.2,dual,MonoidHom.id_apply,
    cycl _ ⟨g,rfl⟩,map_inv a,split _ ⟨g,rfl⟩,inv_one,one_smul]
  rfl

include split cycl hy in
theorem inertia_obstruction (odd : 2 < p) (away : ¬v.1.val ∣ p)
    (off : ∀ g ∈ inertiaAt B v.2, y g = 0)
    {F : G} (fr : IsGeoFrob F.val (resCard B v.2))
    {x : G → H} (hx : primal a π₁ x)
    (vanish : localPairing v odd y x = 0)
    (i : G) (hi : i.val ∈ inertia v.1.val) :
    y (π₁ F⁻¹) (x i) = 0 := by
  let ell := y (π₁ F⁻¹)
  let f : G → k := fun g => ell (x g)
  have cf : ∀ g t, f (g*t) = f g + ψ g * f t := by
    intro g t
    simp only [f,hx.2,MonoidHom.comp_apply,split _ ⟨g,rfl⟩,cycl _ ⟨g,rfl⟩,
      map_add,one_mul]
    rfl
  have add := local_add a v split cycl hy
  have value (t : G) : y (π₁ t) = (δ t).toAdd • ell :=
    unramified_value (p := p) v.2 (fun u => y (π₁ u))
      (hy.1.comp_continuous (continuous_resK B v.2)) add
      (fun u hu => off _ ⟨_,hu,rfl⟩) fr t
  obtain ⟨b,lb,eq⟩ := (zero_pair a v odd hy hx).mp vanish
  refine degree_primitive v.2 odd away (completionConditions (K := B) (p := p) v.2)
    f (hx.1.comp ell) cf ⟨b,lb,eq.trans ?_⟩ i hi
  funext g t
  rw [product,add,add_sub_cancel_left,value,LinearMap.smul_apply,smul_eq_mul,mul_comm]

end MRScout.Residual
#print axioms MRScout.Residual.local_add
#print axioms MRScout.Residual.inertia_obstruction
