import MRField.Release.ScoutDualClasses
import MRField.Release.ScoutMarkAny

/-!
# An evaluation formula for the scalar cup

For x primal and y dual, evaluate y(gh) minus y(g) on x(g).
The formula needs no local lifts. It applies to the absolute group
and to each marked completion with the same proof.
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

def primal (x : G → H) : Prop :=
  IsLocallyConstant x ∧ ∀ g t, x (g*t) = x g + a (r g) (x t)

def product (x : G → H) (y : GK B → D) (g t : G) : k :=
  (y (r (g*t)) - y (r g)) (x g)

omit [NumberField B] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem product_formula (hy : law id₀ a y) (x : G → H) (g t : G) :
    product r x y g t = (dual id₀ a (r g) (y (r t))) (x g) := by
  rw [product,map_mul,hy.2,add_sub_cancel_left]

omit [NumberField B] in
theorem product_lc (cr : Continuous r) (lx : IsLocallyConstant x)
    (ly : IsLocallyConstant y) : LC₂ (𝓝) (product r x y) := by
  intro g t
  have ly' := (IsLocallyConstant.iff_eventually_eq _).mp (ly.comp_continuous cr)
  have lx' := (IsLocallyConstant.iff_eventually_eq _).mp lx
  obtain ⟨U,hu,V,hv,hit⟩ := mul_nhds g t _ (ly' (g*t))
  refine ⟨_,inter_mem hu (inter_mem (lx' g) (ly' g)),V,hv,fun i hi j hj => ?_⟩
  have h1 : y (r (i*j)) = y (r (g*t)) := hit i hi.1 j hj
  have h2 : x i = x g := hi.2.1
  have h3 : y (r i) = y (r g) := hi.2.2
  rw [product,product,h1,h2,h3]

omit [NumberField B] in
theorem evaluate_shift (hy : law id₀ a y) (g t : GK B) (v : H) :
    y (g*t) (a g v) = y g (a g v) + χ₀ g * y t v := by
  rw [hy.2,LinearMap.add_apply,dual,LinearMap.smul_apply,LinearMap.comp_apply]
  change _ + χ₀ g * y t (a g⁻¹ (a g v)) = _
  rw [← Orbits.composition,inv_mul_cancel,map_one]
  rfl

omit [NumberField B] [IsTopologicalGroup G] in
theorem product_closed (hx : primal a r x) (hy : law id₀ a y) :
    s2 ((tateLine B p).comp r) (product r x y) = 0 := by
  funext g t u
  simp only [s2,Boundary.d₂,product,Pi.zero_apply,MonoidHom.comp_apply,
    hx.2 g t,LinearMap.sub_apply,map_add,map_mul,mul_assoc,
    evaluate_shift a hy _ _ (x t)]
  ring

def product_cycle (cr : Continuous r) (hx : primal a r x) (hy : law id₀ a y) :
    cycles ((tateLine B p).comp r) (𝓝) :=
  ⟨_,mem_cycles.mpr ⟨product_lc r cr hx.1 hy.1,product_closed a r hx hy⟩⟩

end MRScout.Residual
#print axioms MRScout.Residual.primal
#print axioms MRScout.Residual.product
#print axioms MRScout.Residual.product_formula
#print axioms MRScout.Residual.product_lc
#print axioms MRScout.Residual.evaluate_shift
#print axioms MRScout.Residual.product_closed
#print axioms MRScout.Residual.product_cycle
