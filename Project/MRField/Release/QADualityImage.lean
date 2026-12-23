import MRField.Release.QADualityRational
import MRField.Release.QADualityPiece

/-!
# The saturated image in the character-field representation

Both directions of the comparison retain the scalar used to clear
the projector. Multiplication by this scalar is injective in the
character field. Thus every saturated integral image spans the
rational image and is its exact preimage in the trace lattice.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 6600
namespace QADuality.Comparison
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp
open Matrix Groups MumfordTate MRScout.Abelian MRScout.Fields MRScout.Digits
open MRField Orbit QAInterp
open scoped OAI.NumberTheory.Transcendence.MumfordTate Classical
attribute [local instance] MRScout.Analytic.exponential
variable {K : IntermediateField ℚ ℂ} [NumberField K] {A : SAV.AbVar K}
    {n : Type} [DecidableEq n] [Fintype n] {X : Sys K n}
variable (p a : ℕ) [hp : Fact p.Prime] (e : (n → ℤ) ≃ₗ[ℤ] MRScout.Digits.L A)
local notation "P" => A.Point (AlgebraicClosure K)
local notation "Y" => QAInterp.Trace A p a
local notation "V" => Points p a (Geom A)
local notation "H" => LastStep p a
local notation "F" => Cyclo.L p a
local notation "O" => Coeff.O p a
local notation "ϖ" => Coeff.pi p a
local notation "ζ" => Cyclo.zeta p a
local notation "ℓ" => prime p
local notation "f₀" => Adic.coord (prime p) e
local notation "ρ" => QAInterp.rep (pointAction A K) p a
local notation "B" => CategoryTheory.End (group A)
local notation "X₀" => Tors A p a K
local notation "U" => AddMonoid.End X₀
local notation "E" => param A p a K
local notation "S" => Module.End F (n → F)
local notation "Q" => Fraction.RatRing p U
local notation "ι" => Fraction.lift p U
local notation "c" => embed p a e
local notation "π₀" => ζ-1
local notation "ι₀" => algebraMap F S
variable (C : Piece A p a)


theorem nonzero : π₀ ≠ 0 :=
  sub_ne_zero.mpr ((Cyclo.primitive p a).ne_one (one_lt_pow₀ hp.out.one_lt (Nat.succ_ne_zero a)))

def space : Submodule F (n → F) :=
  Submodule.span F (Set.range (fun x : C.lattice => c x.val))

def Represents (M : S) : Prop :=
  ∀ x : Y, c (C.effective.tate x) = π₀^C.l • M (c x)

variable {p a e C} {M : Module.End (Cyclo.L p a) (n → Cyclo.L p a)}

omit [DecidableEq n] [Fintype n] in
theorem represents_of_agrees {z : Q} (h : agrees p a e z M)
    (eq : ι C.proj.e = (ι E)^C.l*z) : Represents p a e C M := by
  have ht : agrees p a e (ι C.proj.e) ((ι₀ π₀)^C.l*M) := by
    rw [eq]
    exact Compatible.Common.mul (Compatible.Common.pow (parameter_action p a e) _) h
  intro x
  rw [descend p a e C.effective ht,← map_pow]
  rfl

namespace Represents
variable (h : Represents p a e C M)
include h

omit [DecidableEq n] in
theorem fixed (x : Y) : x ∈ C.lattice ↔ M (c x) = c x := by
  have hinj : Function.Injective c := QADuality.Comparison.injective p a e
  rw [C.mem,← hinj.eq_iff,h x,power]
  constructor
  · intro eq
    have hh := congrArg ((π₀^C.l)⁻¹ • ·) eq
    rwa [inv_smul_smul₀ (pow_ne_zero _ (nonzero p a)),inv_smul_smul₀ (pow_ne_zero _ (nonzero p a))] at hh
  · intro eq
    rw [eq]

omit [DecidableEq n] in
theorem preimage (sq : M*M=M) (x : Y) : x ∈ C.lattice ↔ c x ∈ LinearMap.range M := by
  rw [h.fixed]
  constructor
  · exact fun eq => ⟨_,eq⟩
  · rintro ⟨y,hy⟩
    rw [← hy]
    exact DFunLike.congr_fun sq y

theorem image : space p a e C = LinearMap.range M := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact ⟨c x.val,(h.fixed _).mp x.prop⟩
  · rw [LinearMap.range_eq_map,← span p a e,Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    have hx : c (C.effective.tate x) ∈ space p a e C :=
      Submodule.subset_span ⟨C.project x,rfl⟩
    rw [h x] at hx
    have hy := (space p a e C).smul_mem ((π₀^C.l)⁻¹) hx
    rw [inv_smul_smul₀ (pow_ne_zero C.l (nonzero p a))] at hy
    exact hy

end Represents
end QADuality.Comparison
#print axioms QADuality.Comparison.nonzero
#print axioms QADuality.Comparison.represents_of_agrees
#print axioms QADuality.Comparison.Represents.fixed
#print axioms QADuality.Comparison.Represents.preimage
#print axioms QADuality.Comparison.Represents.image
