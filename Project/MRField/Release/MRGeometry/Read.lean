import MRField.Release.MRGeometry.Matrix
import MRField.Release.QADualityAdicAction
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Etale

/-! # A finite basis test for the comparison with the Tate action

A dual Betti basis need only be normalized on the integral period towers.
This removes the convergence test for every compatible row of lifts.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6500
namespace MRGeometry
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Filter Topology
open Matrix Module Groups RSys MumfordTate MRScout.Fields MRScout.Digits QADuality QADuality.Adic
open scoped OAI.NumberTheory.Transcendence.MumfordTate Classical
attribute [local instance] MRScout.Analytic.exponential
variable {K : IntermediateField ℚ ℂ} [NumberField K] {A : SAV.AbVar K}
    {n : Type} [DecidableEq n] [Fintype n] {X : Sys K n}
variable (ℓ : Nat.Primes) (e : (n → ℤ) ≃ₗ[ℤ] MRScout.Digits.L A)
local notation "Y" => PTate (ℓ : ℕ) (A.Point (AlgebraicClosure K))
local notation "R" => ℚ_[ℓ]

theorem reads_iff :
    Reads ℓ X e ↔ ∀ (g : GK K) (x : Y),
      coord ℓ e (PTate.map (A.act (absolute K g)) x) = (X.rhoAdic ℓ g).val *ᵥ coord ℓ e x := by
  refine ⟨galois ℓ e,fun h g v w hw => ?_⟩
  have he : Presents ℓ (PTate.map (A.act (absolute K g)) (periodTower ℓ v)) w :=
    fun i => (hw i).symm
  rw [← coord_period ℓ e v,← h]
  exact tends ℓ e he

variable {V : Type} [AddCommGroup V] [Module ℚ_[ℓ] V]
    (b : Basis n ℚ_[ℓ] (Dual ℚ_[ℓ] V))
    (ι : PTate (ℓ : ℕ) (A.Point (AlgebraicClosure K)) →+ V)

def normalized : Prop :=
  ∀ i j, b i (ι (periodTower ℓ (e (Pi.single j 1)))) = if i = j then 1 else 0

theorem identify (lin : ∀ (c : ℤ_[ℓ]) (x : Y), ι (PTate.scale c x) = (c : R) • ι x)
    (h : normalized ℓ e b ι) (x : Y) :
    coord ℓ e x = fun i => b i (ι x) := by
  obtain ⟨z,rfl⟩ := synthesize_surjective ℓ e x
  rw [coord_synthesize]
  funext i
  rw [synthesize,map_sum,map_sum]
  simp only [lin,map_smul,h i]
  simp

theorem dual_reads (hx : X.Etale) (T : GK K → V ≃ₗ[R] V)
    (matrix : ∀ g, pullMatrix b (T g⁻¹) = X.rhoAdic ℓ g)
    (act : ∀ (g : GK K) (x : Y), ι (PTate.map (A.act (absolute K g)) x) = T g (ι x))
    (lin : ∀ (c : ℤ_[ℓ]) (x : Y), ι (PTate.scale c x) = (c : R) • ι x)
    (h : normalized ℓ e b ι) :
    Reads ℓ X.dual e := by
  rw [reads_iff]
  intro g x
  have inv : pullMatrix b (T g) = (X.rhoAdic ℓ g)⁻¹ := by
    have a := matrix g⁻¹
    rw [inv_inv] at a
    exact a.trans (map_inv (hx.rhoAdicHom ℓ) g)
  rw [identify ℓ e b ι lin h,identify ℓ e b ι lin h, hx.dual_rhoAdic,act]
  exact evaluate_dual b _ _ inv _

end MRGeometry
#print axioms MRGeometry.reads_iff
#print axioms MRGeometry.identify
#print axioms MRGeometry.dual_reads
