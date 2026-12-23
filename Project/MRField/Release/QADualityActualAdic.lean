import MRField.Release.QADualityAdicAction

/-!
# The adic representation defined directly on geometric points

Form the matrix of the actual point action in period coordinates,
independently of a realization system. Identifying this matrix with
a system is equivalent to the single-prime readings assumption.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5500
namespace QADuality.Adic
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp Filter Topology
open Matrix Groups MumfordTate MRScout.Abelian MRScout.Fields MRScout.Digits MRScout.Periods
open scoped OAI.NumberTheory.Transcendence.MumfordTate Classical
attribute [local instance] MRScout.Analytic.exponential
variable {K : IntermediateField ℚ ℂ} [NumberField K] {A : SAV.AbVar K}
    {n : Type} [DecidableEq n] [Fintype n] {X : Sys K n}
variable (ℓ : Nat.Primes)
local notation "P" => A.Point (AlgebraicClosure K)
local notation "Λ" => MRScout.Digits.L A
local notation "Y" => PTate (ℓ : ℕ) P
local notation "R" => ℚ_[ℓ]
variable (e : (n → ℤ) ≃ₗ[ℤ] MRScout.Digits.L A)
local notation "s" => Sp.pt (algebraMap K ℂ)
local notation "B" => CategoryTheory.End (group A)

local notation "Z" => ℤ_[ℓ]
local notation "c" => coord ℓ e
local notation "T" => periodTower (A := A) ℓ
local notation "G" => SAV.GK K

def matrixOf (f : P →+ P) : Matrix n n R :=
  Matrix.of fun i j => c (PTate.map f (T (e (Pi.single j 1)))) i

theorem matrixOf_eq (f : P →+ P) (x : Y) :
    matrixOf ℓ e f *ᵥ c x = c (PTate.map f x) := by
  have comm (z : Z) (y : Y) : PTate.map f (PTate.scale z y) = PTate.scale z (PTate.map f y) :=
    PTate.ext fun b => map_nsmul f (Scalars.repr z b) (y.val b)
  let B₀ := Matrix.toLinAlgEquiv' (matrixOf ℓ e f)
  change B₀ (c x) = c (PTate.map f x)
  obtain ⟨z,rfl⟩ := synthesize_surjective ℓ e x
  unfold synthesize
  rw [map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [comm,coord_scale,coord_scale,coord_basis,map_smul]
  exact congrArg ((z j : R) • ·) (Matrix.mulVec_single_one (matrixOf ℓ e f) j)

theorem matrix_ext {U V : Matrix n n R} (h : ∀ x : Y, U *ᵥ c x = V *ᵥ c x) : U = V := by
  ext i j
  have eq := h (T (e (Pi.single j 1)))
  rw [coord_basis,Matrix.mulVec_single_one,Matrix.mulVec_single_one] at eq
  exact congrFun eq i

def actual : G →* Matrix n n R where
  toFun g := matrixOf ℓ e (A.act g)
  map_one' := by
    apply matrix_ext ℓ e
    intro x
    rw [matrixOf_eq,Matrix.one_mulVec]
    exact congrArg c (PTate.ext fun r => A.act_one (x.val r))
  map_mul' g t := by
    apply matrix_ext ℓ e
    intro x
    rw [← Matrix.mulVec_mulVec,matrixOf_eq,matrixOf_eq,matrixOf_eq]
    exact congrArg c (PTate.ext fun r => A.act_mul g t (x.val r))

theorem actual_eq (g : G) (x : Y) :
    actual ℓ e g *ᵥ c x = c (PTate.map (A.act g) x) := matrixOf_eq ℓ e _ x

theorem actual_integral (g : G) (i j : n) : ‖actual ℓ e g i j‖ ≤ 1 :=
  integral ℓ e (PTate.map (A.act g) (T (e (Pi.single j 1)))) i

theorem reads_iff :
    Reads ℓ X e ↔ ∀ g : GK K, actual ℓ e (absolute K g) = (X.rhoAdic ℓ g).val := by
  constructor
  · intro h g
    exact matrix_ext ℓ e fun x => (actual_eq ℓ e _ x).trans (galois ℓ e h g x)
  · intro h g v z hz
    have he : Presents ℓ (PTate.map (A.act (absolute K g)) (T v)) z :=
      fun b => (hz b).symm
    rw [← h,← coord_period ℓ e v,actual_eq]
    exact tends ℓ e he

end QADuality.Adic
#print axioms QADuality.Adic.matrixOf_eq
#print axioms QADuality.Adic.actual
#print axioms QADuality.Adic.actual_eq
#print axioms QADuality.Adic.actual_integral
#print axioms QADuality.Adic.reads_iff

