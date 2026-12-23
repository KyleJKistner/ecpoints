import MRField.Release.QADualityResolution
import MRField.Release.QADualityCoefficient
import MRField.Release.QADualityLift

/-!
# Realizing a simple decomposition on the arithmetic trace groups

A single system of geometric idempotents works for all base extensions,
all rotations and all finite levels. The data for the polarization and
the embedding of the algebraic closure are obtained over the base.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 6400
namespace QADuality
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open MRField Orbit MRScout MRScout.Abelian MRScout.Lattice
open scoped Classical
attribute [local instance] MRScout.Analytic.exponential MRScout.Analytic.algebraize
variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ] [Algebra K ℂ]
    [IsScalarTower k K ℂ] (A : SAV.AbVar k)
    {L : (group A).alg.X.Line} (T : AGp.Theta (group A) (Sp.pt (algebraMap k ℂ)) L)
    (j : AlgebraicClosure K →ₐ[K] ℂ) {p a : ℕ} [hp : Fact p.Prime]
local notation "G" => SAV.GK K
local notation "V" => Change.fibre A p a K
local notation "X" => Tors A p a K
local notation "E" => param A p a K
local notation "R" => AddMonoid.End X
local notation "Q" => Fraction.RatRing p R
local notation "ι" => Fraction.lift p R

namespace Constituents.System
variable {A T} {H W : Type} [Monoid H] [AddCommGroup W] [Module (Cyclo.L p a) W]
    {f : RationalEnd A p a →+* Module.End (Cyclo.L p a) W}
    {r : Representation (Cyclo.L p a) H W} (S : Constituents.System f r)

omit [Algebra k ℂ] [Algebra K ℂ] [IsScalarTower k K ℂ] in
def image (K : Type) [Field K] [Algebra k K] (i : S.I) := evaluate A p a K (S.element i)

omit [Algebra k ℂ] [Algebra K ℂ] [IsScalarTower k K ℂ] in
theorem image_mem (i : S.I) : S.image K i ∈ generated A p a K :=
  evaluate_mem A _

omit [Algebra k ℂ] [Algebra K ℂ] [IsScalarTower k K ℂ] in
theorem image_sum : ∑ i, S.image K i = 1 := by
  change ∑ i, evaluate A p a K (S.element i) = 1
  rw [← map_sum,S.sum,map_one]

variable (hT : T.Positive)

def projection (i : S.I) : Projection A T j (S.image K i) :=
  of_end A j hT (S.square i)

local notation "P" => projection j S hT

theorem orthogonal_proj {i t : S.I} (h : i ≠ t) :
    ((P) i).first.e * ((P) t).first.e = 0 ∧ ((P) i).second.e * ((P) t).second.e = 0 := by
  have z (u v : S.I) (e : u ≠ v) : S.image K u * S.image K v = 0 := by
    unfold image
    rw [← map_mul,S.orthogonal u v e,map_zero]
  exact ⟨(((P) i).orthogonal ((P) t) hT (z i t h)).1,
    (((P) t).orthogonal ((P) i) hT (z t i (Ne.symm h))).2⟩

theorem complete :
    ∃ N, (∀ i, ((P) i).l ≤ N) ∧
      (∑ i, E^(N-((P) i).l) * ((P) i).first.e = E^N) ∧
        ∑ i, E^(N-((P) i).l) * ((P) i).second.e = E^N :=
  Projection.both P hT S.image_sum
end Constituents.System

structure Polarization (K : Type) [Field K] [Algebra k K] [Algebra K ℂ] where
  line : (group A).alg.X.Line
  theta : AGp.Theta (group A) (Sp.pt (algebraMap k ℂ)) line
  positive : theta.Positive
  emb : AlgebraicClosure K →ₐ[K] ℂ
  d : ℕ
  pos : 0 < d
  bound : Bounds.Control A theta d

omit [IsScalarTower k K ℂ] in
theorem polarization : Nonempty (Polarization A K) := by
  obtain ⟨L',T',h,_⟩ := MRScout.Local.positive A
  obtain ⟨d,hd,b⟩ := Bounds.uniform A T' h
  exact ⟨⟨L',T',h,IsAlgClosed.lift,d,hd,b⟩⟩

end QADuality
#print axioms QADuality.Constituents.System.image_sum
#print axioms QADuality.Constituents.System.orthogonal_proj
#print axioms QADuality.Constituents.System.complete
#print axioms QADuality.polarization
