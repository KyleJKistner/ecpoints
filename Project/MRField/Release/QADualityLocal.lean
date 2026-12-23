import MRField.Release.QADualityProjection

/-!
# Projected Selmer classes in the local tests

The left input comes from precision r+b and the right input from r.
The return to the full trace group on the first side includes the index
power. No lift of an arbitrary torsion endomorphism to all geometric
points is assumed.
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
open MRScout.Tower MRScout.Reduction

section Finite
variable (φ : SAV.GK K →* Indices p a) (hc : IsLocallyConstant φ)
    {n : ℕ} (z : Change.selmer A φ hc n)

def primaryAt (g : G) : X :=
  ⟨z.val.val g,AddCommGroup.mem_primaryComponent.mpr ⟨n,
    (ramified p a (pointAction A K) φ hc).killed ((Change.selmer_iff A φ hc _ n).mp z.prop g)⟩⟩

omit [Algebra k ℂ] [Algebra K ℂ] [IsScalarTower k K ℂ] in
theorem primaryAt_killed (g : G) : (E^n) (primaryAt A φ hc z g) = 0 :=
  (Primary.killed p).mpr ((Change.selmer_iff A φ hc _ n).mp z.prop g)

omit [Algebra k ℂ] [Algebra K ℂ] [IsScalarTower k K ℂ] in
theorem primaryAt_allowed {u : R} (h : Effective A u) :
    (fun g => (u (primaryAt A φ hc z g)).val) ∈ Change.allowed A φ hc :=
  h.allowed φ hc _ (primaryAt_killed A φ hc z) z.val.prop
end Finite

namespace Projection
variable {A T j} {x : Fraction.RatRing p (AddMonoid.End (Tors A p a K))}
    (P : Projection A T j x) (φ : SAV.GK K →* Indices p a) (hc : IsLocallyConstant φ)
    {t d : ℕ} (hd : 0 < d) (ctrl : Bounds.Control A T d)
    (I : Index P.first.operator t) (hi : I.Invariant (P.action φ hc))
local notation "F" => P.frame φ hc hd ctrl I hi
local notation "bd" => Balanced.bound A T j φ hc hd ctrl
local notation "b" => Loss.cost p a d + (P.l + t) + P.l
local notation "op" => Reduction.parameter (Primary.Frame.pairing F) b
local notation "cover" => Primary.Frame.cover F bd
local notation "invφ" => Reflect.locally φ hc

variable {n r : ℕ}

/-- The class before applying the left loss power. -/
def leftLift (z : Change.selmer A φ hc n) (g : G) : I.space :=
  (F).one.out (primaryAt A φ hc z g)

/-- The class before quotienting by the right radical. -/
def rightLift (z : Change.selmer A φ⁻¹ invφ n) (g : G) : I.space :=
  (F).two.out (primaryAt A φ⁻¹ invφ z g)

theorem left_allowed (z : Change.selmer A φ hc n) :
    (fun g => ((F).one.back (P.leftLift φ hc hd ctrl I hi z g)).val) ∈ Change.allowed A φ hc := by
  simp only [leftLift,P.first_back_out]
  exact primaryAt_allowed A φ hc z ((Effective.parameter (A := A)).pow t |>.mul P.arithmetic.left)

theorem right_allowed (z : Change.selmer A φ⁻¹ invφ n) :
    (fun g => ((F).two.back (P.rightLift φ hc hd ctrl I hi z g)).val)
      ∈ Change.allowed A φ⁻¹ invφ := by
  simp only [rightLift,P.second_back_out]
  exact primaryAt_allowed A φ⁻¹ invφ z P.arithmetic.right

def leftLevel (z : Change.selmer A φ hc (r+b)) (g : G) : level I.operator r :=
  ⟨(I.operator^b) (P.leftLift φ hc hd ctrl I hi z g),
    Tower.down ((F).one.lower (primaryAt_killed A φ hc z g))⟩

def rightLevel (z : Change.selmer A φ⁻¹ invφ r) (g : G) : level op r :=
  ⟨(cover).q (P.rightLift φ hc hd ctrl I hi z g),by
    rw [level.mem,← Reduction.powers]
    exact (congrArg (cover).q ((F).two.lower (primaryAt_killed A φ⁻¹ invφ z g))).trans
      (map_zero _)⟩

/-- The four witnesses used in MRScout.Lattice.Place.allowed. -/
theorem local_inputs (z : Change.selmer A φ hc (r+b)) (w : Change.selmer A φ⁻¹ invφ r) :
    ∃ f g : G → I.space,
      (∀ s, (I.operator^b) (f s) = (P.leftLevel φ hc hd ctrl I hi (r := r) z s).val) ∧
      (∀ s, (cover).q (g s) = (P.rightLevel φ hc hd ctrl I hi w s).val) ∧
      (fun s => ((F).one.back (f s)).val) ∈ Change.allowed A φ hc ∧
      (fun s => ((F).two.back (g s)).val) ∈ Change.allowed A φ⁻¹ invφ :=
  ⟨P.leftLift φ hc hd ctrl I hi z,P.rightLift φ hc hd ctrl I hi w,fun _ => rfl,fun _ => rfl,
    P.left_allowed φ hc hd ctrl I hi z,P.right_allowed φ hc hd ctrl I hi w⟩

end Projection
end QADuality
#print axioms QADuality.primaryAt_allowed
#print axioms QADuality.Projection.left_allowed
#print axioms QADuality.Projection.right_allowed
#print axioms QADuality.Projection.local_inputs
