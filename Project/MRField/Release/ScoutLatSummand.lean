import MRField.Release.ScoutLatFrame
import MRField.Release.ScoutLatTrace

/-!
# From adjoint projectors on primary points to one perfect dual tower

The choices of coordinates, restricted actions and radical are supplied.
The input subgroup is required to be invariant only for the first action.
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
variable {l t d : ℕ} (hd : 0 < d) (ctrl : Bounds.Control A T d)
local notation "r₁" => Orbit.ramified p a (pointAction A K) φ⁻¹ (Reflect.locally φ hc)
local notation "base" => Full.law A T j φ hc
local notation "bd" => Balanced.bound A T j φ hc hd ctrl
local notation "b" => Loss.cost p a d + l + t

def summand (u v : Projector (Primary.operator p D) l) (I : Index u.operator t)
    (hu : Primary.Realized τ D u.e) (hv : Primary.Realized σ D v.e)
    (adj : u.Adjoint v J₀) (hi : I.Invariant (u.action _ (hu.commutes r₀))) :
    Primary.Frame r₀ σ J I.operator (l+t) l := by
  let : CharZero K := (algebraMap K ℂ).charZero
  exact Primary.frame r₀ u v I hu hv r₁ poly_trace base bd (fun n => Full.finite_level A n) adj hi

variable {M : Type} [AddCommGroup M] {E : AddMonoid.End M}
  (Q : Primary.Frame (Orbit.ramified p a (pointAction A K) φ hc)
    (twist (LastStep p a) (pointAction A K) φ⁻¹ (Reflect.locally φ hc))
    (Balanced.form A T j φ hc) E l t)
local notation "F" => parameter (Primary.Frame.pairing Q) b
local notation "Y" => Target (Primary.Frame.pairing Q) b
local notation "f" => Primary.Frame.cover Q bd
local notation "cov" => Primary.Frame.law Q base
local notation "τ₂" => Pass.act b cov

def duality : level F r ≃+ (level E r →+ Additive U) := by
  let : CharZero K := (algebraMap K ℂ).charZero
  exact Q.duality bd (fun n => Full.finite_level A n) r

theorem cup {m : ℕ} (hm : r ≤ Coeff.e p a * m) {x : G → M} {y : G → Y}
    (hx : ∀ g, (E^r) (x g) = 0) (hy : ∀ g, (F^r) (y g) = 0)
    (tx : Test τ (E^b) ((j₀).comp Q.one.back) x)
    (ty : Test σ (f).q ((j₀).comp Q.two.back) y) :
    ∃ z : G → U, IsLocallyConstant z ∧ (∀ g, z g ^ (p^m) = 1) ∧
      ∀ g g', z g * spin g (z g') / z (g*g') =
        (Descend.value f r (x g) ((τ₂).act g (y g'))).toMul :=
  isotropic A T j φ hc r Q.one Q.two Q.left Q.right Q.fit hd ctrl hm hx hy tx ty

theorem action (g : G) (x : M) (y : Y) (hx : (E^r) x = 0) (hy : (F^r) y = 0) :
    (Descend.value f r (Q.act₁.act g x) ((τ₂).act g y)).toMul =
      spin g (Descend.value f r x y).toMul :=
  equivariant A T j φ hc r Q.one Q.two Q.left Q.right Q.fit hd ctrl g x y hx hy

end MRScout.Lattice.Trace
#print axioms MRScout.Lattice.Trace.summand
#print axioms MRScout.Lattice.Trace.duality
#print axioms MRScout.Lattice.Trace.cup
#print axioms MRScout.Lattice.Trace.action
