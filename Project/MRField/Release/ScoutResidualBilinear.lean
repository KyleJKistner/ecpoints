import MRField.Release.ScoutResidualCup

/-!
# The cup as a bilinear map on raw cochains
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

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (r : G →* GK B) {x : G → H} {y : GK B → Dual (ZMod p) H}

def form : (GK B → D) →ₗ[k] (G → H) →ₗ[k] (G → G → k) where
  toFun y := {
    toFun := fun x => product r x y
    map_add' := fun x w => by
      funext i j
      simp only [product,Pi.add_apply,map_add]
    map_smul' := fun c x => by
      funext i j
      simp only [product,Pi.smul_apply,RingHom.id_apply,map_smul] }
  map_add' y z := by
    apply LinearMap.ext
    intro x
    funext i j
    change (y (r (i*j)) + z (r (i*j)) - (y (r i) + z (r i))) (x i) =
      (y (r (i*j)) - y (r i)) (x i) + (z (r (i*j)) - z (r i)) (x i)
    simp only [LinearMap.sub_apply,LinearMap.add_apply]
    abel
  map_smul' c y := by
    apply LinearMap.ext
    intro x
    funext i j
    change (c • y (r (i*j)) - c • y (r i)) (x i) =
      c * ((y (r (i*j)) - y (r i)) (x i))
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,mul_sub]

omit [NumberField B] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem boundary_formula (hy : law id₀ a y) (m : H) :
    product r (fun g => a (r g) m - m) y =
    s1 ((tateLine B p).comp r) (fun g => y (r g) m) := by
  funext g t
  rw [product,map_sub,LinearMap.sub_apply,LinearMap.sub_apply,map_mul,
    evaluate_shift a hy,s1,MonoidHom.comp_apply,map_mul]
  abel

end MRScout.Residual
#print axioms MRScout.Residual.form
#print axioms MRScout.Residual.boundary_formula
