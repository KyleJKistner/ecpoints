import MRField.Release.QADualityClear
import MRField.Release.ScoutLatSummand

/-!
# Arithmetic projectors and the two lattice scales

One rational idempotent gives a pair of integral scaled projections.
The pair, the exponent and the realizations work for all twists. Only the
first member is prescribed. Its reflected adjoint satisfies the same
quadratic equation by boundedness of the radical on the trivial twist.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8500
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

/-- The two projectors share their scaling exponent, even if the
rational idempotent is not self-adjoint. -/
structure Projection (x : Q) where
  l : ℕ
  first : Projector E l
  second : Projector E l
  arithmetic : Arithmetic A T j first.e second.e
  scaled : ι first.e = (ι E)^l * x

namespace Projection

/-- An integral instance with no loss, for the full trace twist. -/
def full : Projection A T j (1 : Q) where
  l := 0
  first := ⟨1,fun _ => rfl,fun _ => rfl⟩
  second := ⟨1,fun _ => rfl,fun _ => rfl⟩
  arithmetic := Arithmetic.one
  scaled := by change ι 1 = _; rw [map_one,pow_zero,one_mul]

variable {A T j} {x : Fraction.RatRing p (AddMonoid.End (Tors A p a K))}

def of_pair (hT : T.Positive) {u v : R} {l : ℕ} (h : Arithmetic A T j u v)
    (e : ι u = (ι E)^l*x) (id : IsIdempotentElem x) : Projection A T j x := by
  let : CharZero k := (algebraMap k ℂ).charZero
  have sq := descend_square A id h.left.comm e
  let φ : G →* Indices p a := 1
  have hc : IsLocallyConstant φ := IsLocallyConstant.const _
  have d := h.paired φ hc
  have radical : ∃ c, MRScout.Tower.Bounded (pairing A T j φ hc) c := by
    obtain ⟨n,hn,ctrl⟩ := Bounds.uniform A T hT
    exact ⟨_, Primary.bound (ramified p a (pointAction A K) φ hc)
      (Balanced.bound A T j φ hc hn ctrl)⟩
  exact ⟨l,d.projector sq,d.dualProjector radical.choose_spec
    (Primary.exhausts (ramified p a (pointAction A K) φ hc)) sq,h,e⟩

theorem exists_of_mem (hT : T.Positive) (hx : x ∈ generated A p a K)
    (id : IsIdempotentElem x) : Nonempty (Projection A T j x) := by
  obtain ⟨m,u,v,h,e⟩ := (Clears.of_mem (j := j) hT hx).parameter
  exact ⟨of_pair hT h e id⟩

def of_mem (hT : T.Positive) (hx : x ∈ generated A p a K)
    (id : IsIdempotentElem x) : Projection A T j x :=
  Classical.choice (exists_of_mem hT hx id)

variable (P : Projection A T j x)
    (φ : SAV.GK K →* Indices p a) (hc : IsLocallyConstant φ)
local notation "r₀" => ramified p a (pointAction A K) φ hc
local notation "σ" => Change.model A φ⁻¹ (Reflect.locally φ hc)
local notation "J" => Balanced.form A T j φ hc

theorem adjoint : P.first.Adjoint P.second (pairing A T j φ hc) :=
  (P.arithmetic.paired φ hc).move

def action := P.first.action _ ((P.arithmetic.left.realized φ hc).commutes r₀)

variable {t d : ℕ} (hd : 0 < d) (ctrl : Bounds.Control A T d)
    (I : Index P.first.operator t) (hi : I.Invariant (P.action φ hc))

/-- Feed the actual integral realizations into the existing coordinate
construction, with an arbitrary invariant first lattice. -/
def frame : Primary.Frame r₀ σ J I.operator (P.l+t) P.l :=
  MRScout.Lattice.Trace.summand A T j φ hc hd ctrl P.first P.second I
    (P.arithmetic.left.realized φ hc)
    (P.arithmetic.right.realized φ⁻¹ (Reflect.locally φ hc)) (P.adjoint φ hc) hi

local notation "F" => P.frame φ hc hd ctrl I hi

theorem first_back_out (z : X) : (F).one.back ((F).one.out z) = (E^t) (P.first.e z) :=
  P.first.scale.back_pow t (P.first.scale.out z)

theorem second_back_out (z : X) : (F).two.back ((F).two.out z) = P.second.e z := by
  unfold frame MRScout.Lattice.Trace.summand Primary.frame
  simp only [Projector.second,Coordinates.back_out]
  rfl

def unchanged : Index P.first.operator 0 :=
  ⟨⊥,fun z hz => by rw [AddSubgroup.mem_bot.mp hz,map_zero]; exact zero_mem _,
    bot_le⟩

theorem unchanged_invariant : P.unchanged.Invariant (P.action φ hc) := by
  intro g z hz
  have e : z = 0 := AddSubgroup.mem_bot.mp hz
  rw [e,map_zero]
  exact zero_mem _

def originalFrame :=
  P.frame φ hc hd ctrl P.unchanged (P.unchanged_invariant φ hc)

end Projection
end QADuality
#print axioms QADuality.Projection.full
#print axioms QADuality.Projection.of_pair
#print axioms QADuality.Projection.of_mem
#print axioms QADuality.Projection.frame
#print axioms QADuality.Projection.first_back_out
#print axioms QADuality.Projection.second_back_out
#print axioms QADuality.Projection.originalFrame
