import MRField.Release.ScoutLatTest
import MRField.Release.ScoutDualLocal

/-!
# Trace twist with coefficient maps defined only on primary torsion

All witnesses in the tests are in the original point group. All
endomorphisms used for the lattice change live on primary torsion.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 7600
namespace MRScout.Lattice.Trace
open MRField Orbit MRScout.Normal MRScout.Abelian MRScout.Tower MRScout.Reduction
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp
open OAI.NumberTheory.Transcendence.Arith.CentralLift
open scoped Classical
variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ]
  [Algebra K ℂ] [IsScalarTower k K ℂ] (A : SAV.AbVar k)
  {L : (group A).alg.X.Line} (T : AGp.Theta (group A) (Sp.pt (algebraMap k ℂ)) L)
  (j : AlgebraicClosure K →ₐ[K] ℂ) {p a : ℕ} [hp : Fact p.Prime]
  (φ : SAV.GK K →* Indices p a) (hc : IsLocallyConstant φ) (r : ℕ)
local notation "G" => SAV.GK K
local notation "U" => (AlgebraicClosure K)ˣ
local notation "P" => A.Point (AlgebraicClosure K)
local notation "τ" => twist (LastStep p a) (pointAction A K) φ hc
local notation "σ" => twist (LastStep p a) (pointAction A K) φ⁻¹ (Reflect.locally φ hc)
local notation "J" => Balanced.form A T j φ hc
local notation "D" => Orbit.delta p a P
local notation "j₀" => AddSubgroup.subtype (AddCommGroup.primaryComponent (Points p a P) p)
local notation "r₀" => Orbit.ramified p a (pointAction A K) φ hc
local notation "J₀" => Primary.form r₀ J
variable {M : Type} [AddCommGroup M] {E : AddMonoid.End M} {l t d : ℕ}
    (u : Scale (Primary.operator p (Orbit.delta p a (A.Point (AlgebraicClosure K)))) E l)
    (v : Scale (Primary.operator p (Orbit.delta p a (A.Point (AlgebraicClosure K)))) E t)
    {α β : DiscreteAction (SAV.GK K) M}
    (left : Carries u (Primary.action p (twist (LastStep p a) (pointAction A K) φ hc)) α)
    (right : Carries v (Primary.action p (twist (LastStep p a) (pointAction A K) φ⁻¹ (Reflect.locally φ hc))) β)
    (fit : Fits (Primary.form (Orbit.ramified p a (pointAction A K) φ hc)
      (Balanced.form A T j φ hc)) u v)
    (hd : 0 < d) (ctrl : Bounds.Control A T d)
local notation "c₀" => Loss.cost p a d
local notation "b" => c₀+l+t
local notation "S" => pull J₀ u v
local notation "F" => parameter S b
local notation "Y" => Target S b
local notation "h" => Primary.bound r₀ (Balanced.bound A T j φ hc hd ctrl)
local notation "bd" => Lattice.bound J₀ u v fit h
local notation "base" => Full.law A T j φ hc
local notation "cov" => Lattice.law (Primary.law r₀ base) left right
local notation "τ₂" => Pass.act b cov
local notation "f" => quotient S b bd

omit [Algebra k ℂ] [Algebra K ℂ] [IsScalarTower k K ℂ] in
include left in
theorem ramified : Ramified α E p (Coeff.e p a) :=
  of_poly (u.descends (Primary.restrict_poly p poly_trace))
    (left.stable (Primary.stable p (r₀).stable))

def perfect : level F r ≃+ (level E r →+ Additive U) := by
  let : CharZero K := (algebraMap K ℂ).charZero
  exact Lattice.duality J₀ u v fit h (fun n => Primary.finite p (Full.finite_level A n)) r

theorem equivariant (g : G) (x : M) (y : Y) (hx : (E^r) x = 0) (hy : (F^r) y = 0) :
    (Descend.value f r (α.act g x) ((τ₂).act g y)).toMul =
      spin g (Descend.value f r x y).toMul :=
  congrArg Additive.toMul (Pass.equivariant cov bd g x y hx hy)

theorem primitive {x : G → M} {y : G → Y}
    (hx : ∀ g, (E^r) (x g) = 0) (hy : ∀ g, (F^r) (y g) = 0)
    (tx : Test τ (E^b) ((j₀).comp u.back) x)
    (ty : Test σ (f).q ((j₀).comp v.back) y) :
    ∃ z : G → U, IsLocallyConstant z ∧ ∀ g g', z g * spin g (z g') / z (g*g') =
        (Descend.value f r (x g) ((τ₂).act g (y g'))).toMul := by
  have orig : Vanishes J τ σ (fun g z => spin g z) :=
    fun n x y hx hy => DualLocal.original A T j φ hc n ⟨x,rfl⟩ ⟨y,rfl⟩ hx hy
  exact Primary.primitive r₀ base left right bd orig hx hy tx ty

theorem isotropic {m : ℕ} (hm : r ≤ Coeff.e p a * m) {x : G → M} {y : G → Y}
    (hx : ∀ g, (E^r) (x g) = 0) (hy : ∀ g, (F^r) (y g) = 0)
    (tx : Test τ (E^b) ((j₀).comp u.back) x)
    (ty : Test σ (f).q ((j₀).comp v.back) y) :
    ∃ z : G → U, IsLocallyConstant z ∧ (∀ g, z g ^ (p^m) = 1) ∧
      ∀ g g', z g * spin g (z g') / z (g*g') =
        (Descend.value f r (x g) ((τ₂).act g (y g'))).toMul := by
  let : CharZero K := (algebraMap K ℂ).charZero
  obtain ⟨z,lc,eq⟩ := primitive A T j φ hc r u v left right fit hd ctrl hx hy tx ty
  exact Roots.normalize (pow_pos hp.out.pos m) z lc _ eq (fun g g' =>
    Lattice.exponent (ramified A φ hc u left) f _ _ (hx g)
      (Pass.levelled (Pass.stable b cov) g (hy g')) hm)

end MRScout.Lattice.Trace
#print axioms MRScout.Lattice.Trace.ramified
#print axioms MRScout.Lattice.Trace.perfect
#print axioms MRScout.Lattice.Trace.equivariant
#print axioms MRScout.Lattice.Trace.isotropic
