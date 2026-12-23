import MRField.Release.QADualityDenominators
import MRField.Release.QADualityTwist

/-!
# A primitive point class stays nonzero in the character-field space

If its rational representative were a boundary, clear the one vector
giving that boundary into the saturated image. Reading at 1+r after
clearing by the r-th parameter power gives a boundary at level one.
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
variable (hc : X.ArithmeticComparison) (φ : SAV.GK K →* Indices p a)
local notation "ι" => Cyclo.integral p a
local notation "R" => Betti.model hc p a
local notation "c" => embed p a e

variable (C : Piece A p a)
local notation "G" => SAV.GK K
local notation "W" => space p a e C
local notation "σ" => twisted p a hc φ
local notation "π₀" => ζ-1
local notation "U" => C.lattice


omit [DecidableEq n] [Fintype n] in
theorem in_space (x : U) : c x.val ∈ W := Submodule.subset_span ⟨x,rfl⟩

theorem clear_into {M : Module.End F (n → F)} (h : Represents p a e C M)
    (sq : M*M = M) {v : n → F} (hv : v ∈ W) :
    ∃ (r : ℕ) (x : U), c x.val = π₀^r • v := by
  obtain ⟨r,y,hy⟩ := clear_pi p a e v
  have h' : y ∈ U := by
    rw [h.preimage sq,hy,← h.image]
    exact (W).smul_mem _ hv
  exact ⟨r,⟨y,h'⟩,hy⟩

def NontrivialClass (f : G → n → F) : Prop :=
  (∀ g, f g ∈ W) ∧
  (∀ g h, f (g*h) = f g + σ g (f h)) ∧
  ¬∃ v ∈ W, ∀ g, f g = σ g v - v

variable (hφ : IsLocallyConstant φ) (read : Reads (prime p) X e)

include read in
theorem of_boundary {x : G → U} (v : U) (r : ℕ)
    (he : ∀ g, π₀^r • c (x g).val = σ g (c v.val) - c v.val) :
    C.KilledAt φ hφ x 1 := by
  refine ⟨C.component (1+r) v,fun g => ?_⟩
  have h : ϖ^r • (x g).val = QAInterp.scalar p a (φ g)⁻¹ • ρ g v.val - v.val := by
    apply injective p a e
    rw [power,map_sub,twisted_action p a e hc φ read,he]
  have eq := congrArg (fun t : Y => t.val (1+r)) h
  change ϖ^r • (x g).val.val (1+r) =
    QAInterp.scalar p a (φ g)⁻¹ • untwisted (pointAction A K) p a g (v.val.val (1+r)) -
      v.val.val (1+r) at eq
  rw [Cofinal.jump,QAInterp.scalar_smul] at eq
  exact eq

include read in
theorem primitive_class {M : Module.End F (n → F)} (h : Represents p a e C M)
    (sq : M*M = M) {x : G → U} (hx : C.FromPoints φ hφ x) (nz : ¬ C.KilledAt φ hφ x 1) :
    NontrivialClass p a e hc φ C (fun g => c (x g).val) := by
  refine ⟨fun g => in_space p a e C (x g),fun g t => ?_,?_⟩
  · change c (x (g*t)).val = c (x g).val + σ g (c (x t).val)
    rw [hx.cross]
    exact (map_add c _ _).trans
      (congrArg (c (x g).val + ·) (piece_action p a e hc φ read C g (x t)))
  · rintro ⟨v,hv,eq⟩
    change ∀ g, c (x g).val = σ g v - v at eq
    obtain ⟨r,y,hy⟩ := clear_into p a e C h sq hv
    apply nz
    apply of_boundary p a e hc φ C hφ read y r
    intro g
    rw [eq,hy,map_smul,smul_sub]

end QADuality.Comparison
#print axioms QADuality.Comparison.clear_into
#print axioms QADuality.Comparison.of_boundary
#print axioms QADuality.Comparison.primitive_class
