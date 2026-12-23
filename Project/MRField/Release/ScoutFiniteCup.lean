import MRField.Release.ScoutAcross
import MRField.Release.ScoutDualPlaces

/-!
# Local triviality on the arithmetic decomposition group

The output has exactly the unit-valued boundary condition used in
UnitGlobal.sum. The lift on the host side is selected internally.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 7600
namespace MRScout.FiniteCup
open MRScout.Tower MRScout.Reduction MRScout.DualPlaces
open MRField Orbit MRScout.Normal MRScout.Abelian
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.CentralLift
open OAI.NumberTheory.Transcendence.Arith.Local
open scoped Classical
variable {k K : Type} [Field k] [Field K] [Algebra k K] [NumberField K]
  [Algebra k ℂ] [Algebra K ℂ] [IsScalarTower k K ℂ]
    (A : SAV.AbVar k) {L : (group A).alg.X.Line}
    (T : AGp.Theta (group A) (Sp.pt (algebraMap k ℂ)) L)
    (j : AlgebraicClosure K →ₐ[K] ℂ)
    {p a : ℕ} [hp : Fact p.Prime] (φ : SAV.GK K →* Indices p a)
    (hc : IsLocallyConstant φ) (r : ℕ)
local notation "V" => Change.fibre A p a K
local notation "D" => Change.D A p a K
local notation "G" => SAV.GK K
local notation "J" => Balanced.form A T j φ hc
variable {d : ℕ} (hpos : 0 < d) (ctrl : Bounds.Control A T d)
local notation "C" => Loss.cost p a d
local notation "W" => Target J C
local notation "D'" => parameter J C
local notation "B" => Balanced.bound A T j φ hc hpos ctrl

variable {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)
local notation "K₀" => Arch.number K
local notation "v" => PlaceMap.place K₀ ι

theorem selmer (x : Change.selmer A φ hc r)
    (y : G → W) (hy : ∀ g, (D' ^ r) (y g) = 0)
    (ty : letI := Selected.scalars k K
          ∀ f : SAV.Lift k K K₀, DualTest.test A T j (((v).lift k).comp f) φ hc C y) :
    UnitLocal.trivialAt ι (Across.archive (cup A T j φ hc r B x.val.val y)) := by
  apply Across.atPlace ι k
  let := Selected.scalars k K
  intro f
  obtain ⟨b,lb,_,e⟩ := DualPlaces.selmer A T j φ hc r hpos ctrl
    (Nat.le_mul_of_pos_left r (Coeff.e_pos p a)) x y hy f v (ty f)
  exact ⟨b,lb,e⟩

theorem projected (x : Change.selmer A φ hc r)
    (y : Change.allowed A φ⁻¹ (Reflect.locally φ hc))
    (hy : ∀ g, (D ^ r) (y.val g) ∈ rad J C) :
    UnitLocal.trivialAt ι (Across.archive
      (cup A T j φ hc r B x.val.val (fun g => project J C (y.val g)))) := by
  apply Across.atPlace ι k
  let := Selected.scalars k K
  intro f
  obtain ⟨b,lb,_,e⟩ := DualPlaces.projected A T j φ hc r hpos ctrl
    (Nat.le_mul_of_pos_left r (Coeff.e_pos p a)) x y hy f v
  exact ⟨b,lb,e⟩

end MRScout.FiniteCup
#print axioms MRScout.FiniteCup.selmer
#print axioms MRScout.FiniteCup.projected
