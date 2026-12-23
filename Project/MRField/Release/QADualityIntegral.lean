import MRField.Release.QADualityArithmetic
import MRField.Release.QADualityModel
import MRField.Release.QADualityPositive

/-!
# Integral pairs acting on the actual trace groups

In addition to adjunction for the primary Weil pairing we retain a
matrix description on all geometric points. Inversion on indices
conjugates the transposed shift into the original shift.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000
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
variable (hT : T.Positive)
local notation "B" => CategoryTheory.End (group A)
local notation "W" => A.Point (AlgebraicClosure K)
local notation "D" => Change.D A p a K
local notation "I" => Indices p a
local notation "α" => Copies.action (MRScout.Abelian.action A (AlgebraicClosure K)) I
local notation "d" => AddSubgroup.subtype (Orbit.integral (LastStep p a) W)
local notation "e" => AddMonoidHom.comp d Reflect.rev
local notation "P" => AGp.Theta.riemann T (abVar A) hT
local notation "res" => restrictRing p V
local notation "S" => simultaneous A p a K

abbrev Matrices (u v : AddMonoid.End V) : Prop :=
  Copies.Witness (differential A) (P).form α d e u v

structure IntegralPair (u v : AddMonoid.End V) : Prop where
  left : u ∈ S
  right : v ∈ S
  arith : Arithmetic A T j (res u) (res v)
  matrices : Matrices A T hT u v

namespace IntegralPair
variable {A T j hT} {u v y z : AddMonoid.End (Change.fibre A p a K)}

theorem add (h : IntegralPair A T j hT u v) (k : IntegralPair A T j hT y z) :
    IntegralPair A T j hT (u+y) (v+z) :=
  ⟨(S).add_mem h.left k.left,(S).add_mem h.right k.right,
    by rw [map_add,map_add]; exact h.arith.add k.arith,h.matrices.add k.matrices⟩

theorem neg (h : IntegralPair A T j hT u v) : IntegralPair A T j hT (-u) (-v) :=
  ⟨(S).neg_mem h.left,(S).neg_mem h.right,
    by rw [map_neg,map_neg]; exact h.arith.neg,h.matrices.neg⟩

theorem mul (h : IntegralPair A T j hT u v) (k : IntegralPair A T j hT y z) :
    IntegralPair A T j hT (u*y) (z*v) :=
  ⟨(S).mul_mem h.left k.left,(S).mul_mem k.right h.right,
    by rw [map_mul,map_mul]; exact h.arith.mul k.arith,h.matrices.mul k.matrices⟩

theorem of_period (f g : B) (h : PeriodAdjoint A T hT f g) :
    IntegralPair A T j hT (geom A p a K f) (geom A p a K g) := by
  refine ⟨fun φ hc => geom_preserves A f φ hc,fun φ hc => geom_preserves A g φ hc,
    Arithmetic.of_period _ _ _ h,?_⟩
  refine ⟨_,_,Copies.adj_row (Equiv.refl I) f g (PeriodAdjoint.real A T hT h),?_,?_⟩
  · intro x
    funext i
    rw [Copies.action_row]
    rfl
  · intro x
    funext i
    rw [Copies.action_row]
    rfl

theorem one : IntegralPair A T j hT (1 : AddMonoid.End V) 1 := by
  have h := of_period (j := j) (p := p) (a := a) (1 : B) 1 (PeriodAdjoint.one A T hT)
  rwa [map_one] at h

theorem zero : IntegralPair A T j hT (0 : AddMonoid.End V) 0 := by
  have h : IntegralPair A T j hT (1 : AddMonoid.End V) 1 := one
  simpa only [add_neg_cancel] using h.add h.neg

theorem rotation : IntegralPair A T j hT (D+1) (D+1) := by
  have hd : D ∈ S := fun φ hc => delta_preserves A φ hc
  refine ⟨(S).add_mem hd (S).one_mem,(S).add_mem hd (S).one_mem,?_,?_⟩
  · rw [map_add,map_one]
    exact Arithmetic.parameter.add Arithmetic.one
  let t : I := generator (p^(a+1))
  have eq : D + 1 = shift (LastStep p a) W t := sub_add_cancel _ _
  rw [eq]
  refine ⟨_,_,Copies.adj_row (Equiv.mulLeft t) (1 : B) 1
    (PeriodAdjoint.real A T hT (PeriodAdjoint.one A T hT)),?_,?_⟩
  · intro x
    funext i
    rw [Copies.action_row,map_one]
    rfl
  · intro x
    funext i
    rw [Copies.action_row,map_one]
    change (Reflect.rev x).val (t⁻¹ * i) = (Reflect.rev (shift (LastStep p a) W t x)).val i
    rw [Reflect.moved]
    rfl

theorem parameter : IntegralPair A T j hT D D := by
  have h : IntegralPair A T j hT (D+1) (D+1) := rotation
  simpa only [add_neg_cancel_right] using h.add one.neg

theorem reflect (h : IntegralPair A T j hT u v)
    (φ : SAV.GK K →* Indices p a) (hc : IsLocallyConstant φ)
    (kill : ∀ y ∈ (Change.model A φ⁻¹ (Reflect.locally φ hc)).fixed, IsOfFinAddOrder (v y))
    (x : V) (hx : x ∈ (Change.model A φ hc).fixed) : IsOfFinAddOrder (u x) := by
  have hu : Preserves A φ hc u := h.left φ hc
  let y := Reflect.rev (u x)
  have hy : y ∈ (Change.model A φ⁻¹ (Reflect.locally φ hc)).fixed := by
    intro g
    apply Function.LeftInverse.injective (show Function.LeftInverse
      (Reflect.rev : AddMonoid.End V) Reflect.rev from Reflect.twice)
    change Reflect.rev ((twist (LastStep p a) (pointAction A K) φ⁻¹ (Reflect.locally φ hc)).act g y) = Reflect.rev y
    rw [Reflect.action (pointAction A K) φ hc]
    have e₀ : Reflect.rev y = u x := Reflect.twice _
    rw [e₀]
    exact (DFunLike.congr_fun (hu.stable g).eq x).trans (congrArg u (hx g))
  exact h.matrices.reflect (fun _ _ => factor_real A T hT) (fun _ _ => Subtype.ext)
    x y (congrArg (d) (Reflect.twice _).symm) (kill y hy)

end IntegralPair
end QADuality
#print axioms QADuality.IntegralPair.mul
#print axioms QADuality.IntegralPair.of_period
#print axioms QADuality.IntegralPair.parameter
#print axioms QADuality.IntegralPair.reflect
