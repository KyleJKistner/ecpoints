import MRField.Release.QADualityActualModel
import MRField.Release.QADualityAverageProjection
import MRField.Release.QADualityCommutant

/-!
# From the two ground-field Tate theorems to a splitting at every layer

Both geometric hypotheses concern only the original p-adic Tate
action on the abelian variety. The ramified field, trace group,
character, projections and the pairing are absent from those inputs.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6500
namespace QADuality.Betti
open AlgebraicGeometry CategoryTheory Matrix OAI.NumberTheory.Transcendence
open Groups RSys MumfordTate Arith.Local AGp
open MRScout MRScout.Abelian
open scoped OAI.NumberTheory.Transcendence.MumfordTate Classical
attribute [local instance] MRScout.Analytic.exponential MRScout.Analytic.algebraize
variable {K : IntermediateField ℚ ℂ} [NumberField K] {n : Type} [DecidableEq n] [Fintype n]
  {X : Sys K n} {M : MHS n} (A : SAV.AbVar K)
local notation "sK" => Sp.pt (algebraMap K ℂ)
variable (m : (group A).Mark (Sp.pt (algebraMap K ℂ)) n) (hi : m.Integral)
    (p : ℕ) [hp : Fact p.Prime]
open MRField Orbit
local instance (priority := high) : Algebra ℤ (CategoryTheory.End (group A)) :=
  Ring.toIntAlgebra _
local notation "k" => ℚ_[p]
local notation "ℓ" => Comparison.prime p
local notation "e" => m.int hi
local notation "G" => SAV.GK K
local notation "μ" => Adic.actual ℓ e
local notation "f" => Periods.matrix A m hi
local notation "E" => ScalarMatrix.extend f k

def rational : Representation k G (n → k) :=
  Matrix.toLinAlgEquiv'.toRingEquiv.toRingHom.toMonoidHom.comp μ

structure TateInput : Prop where
  semisimple : (rational A m hi p).IsSemisimpleRepresentation
  isogeny : ∀ R : Matrix n n k, (∀ g : G, Commute R (μ g)) → R ∈ (E).range.toSubmodule

abbrev ActualSplitting (a : ℕ) :=
  Constituents.System (marked A m hi p a) (Comparison.Actual.model p a e)

variable {A m hi p} (D : TateInput A m hi p) (a : ℕ)
local notation "F" => Cyclo.L p a
local notation "ι" => algebraMap k F
local notation "σ" => Comparison.Actual.model p a e
local notation "φ" => marked A m hi p a
local notation "ρ" => rational A m hi p

theorem extends_rational (g : G) (x : n → k) : σ g (ι ∘ x) = ι ∘ ρ g x :=
  (funext (RingHom.map_mulVec ι (μ g) x)).symm

include D in
theorem TateInput.extended_semisimple : (σ).IsSemisimpleRepresentation := by
  have hζ : (Cyclo.basis p a).gen ^ (p^(a+1)) = 1 := by
    rw [Cyclo.generator]
    exact (Cyclo.primitive p a).pow_eq_one
  have nz : (Cyclo.basis p a).gen ≠ 0 := by
    rw [Cyclo.generator]
    exact (Cyclo.primitive p a).ne_zero (pow_pos hp.out.pos _).ne'
  exact Extension.semisimple (Cyclo.basis p a) (p^(a+1)) hζ nz ρ σ
    (extends_rational (A := A) (m := m) (hi := hi) (p := p) a)
    (Nat.cast_ne_zero.mpr (pow_pos hp.out.pos _).ne') D.semisimple

include D in
theorem TateInput.extended_commutant (u : Module.End F (n → F))
    (h : ∀ g, Commute u (σ g)) : u ∈ Set.range φ := by
  let R := Matrix.toLinAlgEquiv'.symm u
  have eq : Matrix.toLinAlgEquiv' R = u := Matrix.toLinAlgEquiv'.apply_symm_apply u
  have hh (g : G) : Commute R ((μ g).map ι) := by
    apply Matrix.toLinAlgEquiv'.injective
    rw [map_mul,map_mul,eq]
    exact (h g).eq
  obtain ⟨x,hx⟩ := Extension.extend_commutant (Cyclo.basis p a).basis f μ D.isogeny R hh
  exact ⟨x,(congrArg (Matrix.toLinAlgEquiv' : Matrix n n F ≃ₐ[F] _) hx).trans eq⟩

include D in
theorem TateInput.splitting : Nonempty (ActualSplitting A m hi p a) :=
  Constituents.lift φ (D.extended_semisimple a) (faithful A m hi F) (D.extended_commutant a)

def TateInput.family : ActualSplitting A m hi p a := Classical.choice (D.splitting a)

end QADuality.Betti
#print axioms QADuality.Betti.rational
#print axioms QADuality.Betti.extends_rational
#print axioms QADuality.Betti.TateInput.extended_semisimple
#print axioms QADuality.Betti.TateInput.extended_commutant
#print axioms QADuality.Betti.TateInput.splitting
#print axioms QADuality.Betti.TateInput.family

