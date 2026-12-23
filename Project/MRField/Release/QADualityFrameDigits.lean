import MRField.Release.QADualityAtPoints
import MRField.Release.QADualityCocycles

/-!
# Crossed functions in the actual changed and corrected coordinates

These are the cochains used by points_trivialAt. They are locally
constant, satisfy the equations for the actions of the paired frame
and are compatible under every parameter reduction.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7800
namespace QADuality
open MRField Orbit SAV QAInterp MRChecks.Power MRScout.Lattice
open scoped Classical


private theorem crossed_level {G M N : Type} [Group G] [TopologicalSpace G]
    [AddCommGroup M] [AddCommGroup N] {α : DiscreteAction G M} {β : DiscreteAction G N}
    {D : AddMonoid.End N} (st : β.stable D) {r : ℕ} (f : M →+ N)
    (hf : ∀ g z, f (α.act g z) = β.act g (f z))
    {x : G → M} (hx : α.crossed x) (y : G → level D r)
    (he : ∀ g, f (x g) = (y g).val) :
    (level.action r st).crossed y := by
  refine ⟨?_,fun g h => Subtype.ext ?_⟩
  · apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hx.1 g] with h hh
    exact Subtype.ext ((he h).symm.trans ((congrArg f hh).trans (he g)))
  · change (y (g*h)).val = (y g).val + β.act g (y h).val
    rw [← he,← he,← he,hx.2,map_add,hf]

variable {k : Type} [Field k] (A : SAV.AbVar k) {p a : ℕ} [hp : Fact p.Prime]
local notation "G" => GK k
local notation "Y" => QAInterp.Trace A p a
local notation "V" => Change.fibre A p a k
local notation "X" => Tors A p a k
local notation "D" => Change.D A p a k
local notation "E" => param A p a k
local notation "R" => Coeff.O p a
local notation "ϖ" => Coeff.pi p a
local notation "ρ" => QAInterp.rep (pointAction A k) p a
local notation "γ" => untwisted (pointAction A k) p a


theorem Piece.FromPoints.primary {A : SAV.AbVar k} {C : Piece A p a}
    {φ : GK k →* Indices p a} {hc : IsLocallyConstant φ}
    {x : GK k → C.lattice} (hx : C.FromPoints φ hc x) (r : ℕ) :
    (Primary.action p (Change.model A φ hc)).crossed
      (fun g => QADuality.Trace.digitAt A (x g).val r) := by
  refine ⟨?_,fun g h => Subtype.ext ((hx.crossed r).2 g h)⟩
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (hx.crossed r).1 g] with h hh
  exact Subtype.ext hh

open AlgebraicGeometry OAI.NumberTheory.Transcendence MRScout.Abelian
variable {A} [Algebra k ℂ] {L : (group A).alg.X.Line}
    {T : AGp.Theta (group A) (Sp.pt (algebraMap k ℂ)) L}
    {j : AlgebraicClosure k →ₐ[k] ℂ}
local notation "Q" => Fraction.RatRing p (AddMonoid.End (Tors A p a k))
open MRScout MRScout.Tower MRScout.Reduction
namespace Projection
variable {u : Fraction.RatRing p (AddMonoid.End (Tors A p a k))}
    (P : Projection A T j u) (φ : GK k →* Indices p a) (hc : IsLocallyConstant φ)
    {t d : ℕ} (hd : 0 < d) (ctrl : Bounds.Control A T d)
    (I : Index P.first.operator t) (hi : I.Invariant (P.action φ hc))
local notation "F" => P.frame φ hc hd ctrl I hi
local notation "bd" => Balanced.bound A T j φ hc hd ctrl
local notation "b" => Loss.cost p a d + (P.l + t) + P.l
local notation "op" => Reduction.parameter (Primary.Frame.pairing F) b
local notation "cover" => Primary.Frame.cover F bd
local notation "invφ" => Reflect.locally φ hc
local notation "U" => P.direct.lattice
local notation "W" => P.opposite.lattice
local notation "ι" => I.proj
local notation "C" => P.chart φ hc hd ctrl I hi
local notation "H" => Pass.stable b (Primary.Frame.law F (Full.law A T j φ hc))
variable (r : ℕ)

local notation "law" => Primary.Frame.law F (Full.law A T j φ hc)
local notation "L₀" => Pass.Law.left law

theorem left_crossed {x : G → U} (hx : P.direct.FromPoints φ hc x) :
    (level.action r L₀).crossed (fun g => P.left_digit I r (x g)) :=
  crossed_level L₀ (F).one.out (F).left.out (hx.primary (r+P.l)) _
    (fun g => P.left_recover φ hc hd ctrl I hi r (x g))

theorem right_crossed {y : G → W} (hy : P.opposite.FromPoints φ⁻¹ invφ y) :
    (level.action r H).crossed (fun g => P.right_digit φ hc hd ctrl I hi r (y g)) :=
  crossed_level H ((cover).q.comp (F).two.out)
    (fun g z => congrArg (cover).q ((F).right.out g z)) (hy.primary (r+P.l)) _
    (fun g => congrArg (cover).q (P.right_recover φ hc hd ctrl I hi r (y g)))

theorem left_reduce (s : ℕ) (x : U) :
    level.reduce I.operator r s (P.left_digit I (r+s) x) = P.left_digit I r x :=
  Subtype.ext ((I.scale.out_pow s _).symm.trans (congrArg ι (P.direct.component_pow r s x)))

theorem right_reduce (s : ℕ) (y : W) :
    level.reduce op r s (P.right_digit φ hc hd ctrl I hi (r+s) y) =
      P.right_digit φ hc hd ctrl I hi r y := by
  apply Subtype.ext
  exact (Reduction.powers cover s _).symm.trans (congrArg (cover).q
    (((C).unitScale.out_pow s _).symm.trans
      (congrArg (C).iso (P.opposite.component_pow r s y))))

end Projection
end QADuality
#print axioms QADuality.Piece.FromPoints.primary
#print axioms QADuality.Projection.left_crossed
#print axioms QADuality.Projection.right_crossed
#print axioms QADuality.Projection.left_reduce
#print axioms QADuality.Projection.right_reduce
