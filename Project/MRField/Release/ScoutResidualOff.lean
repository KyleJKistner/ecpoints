import MRField.Release.ScoutResidualCup

/-!
# The support of the global cup

Use the vanishing of the dual cocycle at fixed places. Elsewhere
right-inertia invariance of the two original functions suffices.
This includes residue characteristic p.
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

variable {x : GK B → H} {y : GK B → Dual (ZMod p) H}
    (hx : primal a (MonoidHom.id (GK B)) x) (hy : law (MonoidHom.id (GK B)) a y)

variable {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)
local notation "π₁" => resK B ι
local notation "δ" => localDegree B ι
local notation "G" => localGal B ι

def globalCycle : cycles χ₀ (𝓝) :=
  product_cycle a id₀ continuous_id hx hy

def globalClass : (absoluteConditions B p).H2 :=
  (absoluteConditions B p).cls (globalCycle a hx hy)

theorem by_degree {Y : Type} [Zero Y] (f : GK B → Y)
    (right : ∀ g t, f t = 0 → f (g*t) = f g)
    (off : ∀ i ∈ inertiaAt B ι, f i = 0)
    {u v : G} (e : δ u = δ v) : f (π₁ u) = f (π₁ v) := by
  have hi : δ (u⁻¹*v) = 1 := by rw [map_mul,map_inv,e,inv_mul_cancel]
  have hz : f (π₁ (u⁻¹*v)) = 0 :=
    off _ ⟨_,(localDegree_eq_one B ι).mp hi,rfl⟩
  have r := right (π₁ u) _ hz
  rw [← map_mul,mul_inv_cancel_left] at r
  exact r.symm

include hx hy in
theorem factors (at_v : (∀ g ∈ decompAt B ι, y g = 0) ∨
    ((∀ g ∈ inertiaAt B ι, x g = 0) ∧ (∀ g ∈ inertiaAt B ι, y g = 0))) :
    Factors₂ δ (fun u v => product id₀ x y (π₁ u) (π₁ v)) := by
  intro g t i j e₁ e₂
  simp only [product,MonoidHom.id_apply,← map_mul]
  rcases at_v with zero | ⟨xo,yo⟩
  · have all (u : G) : y (π₁ u) = 0 := zero _ ⟨_,rfl⟩
    simp only [all,sub_zero,LinearMap.zero_apply]
  have rx (g t : GK B) (h : x t = 0) : x (g*t) = x g := by
    rw [hx.2,h,map_zero,add_zero]
  have ry (g t : GK B) (h : y t = 0) : y (g*t) = y g := by
    rw [hy.2,h,dual,LinearMap.zero_comp,smul_zero,add_zero]
  have em : δ (g*i) = δ (t*j) := by rw [map_mul,map_mul,e₁,e₂]
  rw [by_degree ι y ry yo em,by_degree ι y ry yo e₁,by_degree ι x rx xo e₁]

include hx hy in
theorem supported_cup {A : Set (FinPlace B)}
    (off : ∀ v ∉ A, (∀ g ∈ decompGroup v, y g = 0) ∨
       ((∀ g ∈ inertiaGroup v, x g = 0) ∧ (∀ g ∈ inertiaGroup v, y g = 0))) :
    Supported A (globalClass a hx hy) := by
  let z := globalCycle a hx hy
  obtain ⟨lz,cz⟩ := mem_cycles.mp z.property
  intro q _ j hj
  let v := finPlace B j
  let i := pointAt v
  have f : Factors₂ (localDegree B i) (fun g t => z.val (resK B i g) (resK B i t)) :=
    factors a hx hy i (off v hj)
  obtain ⟨b,hb,db,_⟩ := Procyclic.Cycle.numberField
    ((scalar_cycle (lc_tateLine B p) lz cz).pull _ (continuous_resK B i)) f
  exact (restrict_zero j z).mpr (solvable_of_pointAt lz cz j ⟨b,hb,db⟩)

end MRScout.Residual
#print axioms MRScout.Residual.globalCycle
#print axioms MRScout.Residual.globalClass
#print axioms MRScout.Residual.by_degree
#print axioms MRScout.Residual.factors
#print axioms MRScout.Residual.supported_cup
