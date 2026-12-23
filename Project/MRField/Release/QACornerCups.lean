import MRField.Release.QACornerMixed
import MRField.Release.QACornerOrthogonal

/-!
# The two orthogonality inputs at one selected place

The lower character can differ from the upper character. Local return
preservation is needed only before the further power and quotient.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option maxRecDepth 12500
namespace QACorner.Lattice
open MRScout MRScout.Lattice
open MRField Orbit MRScout.Normal MRScout.Abelian MRScout.Tower MRScout.Reduction
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp
open OAI.NumberTheory.Transcendence.Arith.CentralLift
open scoped Classical
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (A : SAV.AbVar K)
  {L : (group A).alg.X.Line} (T : AGp.Theta (group A) (Sp.pt (algebraMap K ℂ)) L)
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
variable {M : Type} [AddCommGroup M] {E : AddMonoid.End M}
  (Q : Primary.Frame (Orbit.ramified p a (pointAction A K) φ hc)
    (twist (LastStep p a) (pointAction A K) φ⁻¹ (Reflect.locally φ hc))
    (Balanced.form A T j φ hc) E l t)
local notation "F" => parameter (Primary.Frame.pairing Q) b
local notation "Y" => Target (Primary.Frame.pairing Q) b
local notation "f" => Primary.Frame.cover Q bd
local notation "cov" => Primary.Frame.law Q base
local notation "τ₂" => Pass.act b cov
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
variable {ℓ : ℕ} [Fact ℓ.Prime] (i : qbar →+* Qpbar ℓ)
local notation "K₀" => Arch.number K
local notation "v" => PlaceMap.place K₀ i
local notation "w" => completion K K i
local notation "H" => Pass.stable b cov
local notation "L₀" => Pass.Law.left cov

local notation "π" => Coeff.pi p a
local notation "inv" => Reflect.locally φ hc
local notation "power" => powered (Family.onto (Primary.Frame.pairing Q)) b
local notation "quot" => radical (Primary.Frame.pairing Q) b
local notation "left" => Scale.comp (Primary.Frame.one Q) power
local notation "right" => Scale.comp (Primary.Frame.two Q) quot
local notation "ret₁" => LocalRule.Returns (Kummer.rule A φ hc (point i)) p
  (AddMonoidHom.comp (Scale.back (Primary.Frame.one Q)) (Scale.out (Primary.Frame.one Q)))
local notation "ret₂" => LocalRule.Returns (Kummer.rule A φ⁻¹ inv (point i)) p
  (AddMonoidHom.comp (Scale.back (Primary.Frame.two Q)) (Scale.out (Primary.Frame.two Q)))

open Finset
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module (Coeff.O p a) V] [Module (Coeff.O p a) W]
    (q : Readings (Coeff.pi p a) V E)
    (u : Readings (Coeff.pi p a) W (parameter Q.pairing (Loss.cost p a d+l+t)))
    {ι : Type} [DecidableEq ι] {z : ι} {I : Finset ι}
    {C : Facets (Coeff.pi p a) z I (SAV.GK K) V}
    {C' : Facets (Coeff.pi p a) z I (SAV.GK K) W}
    (cx : q.Compatible C Q.act₁)
    (cy : u.Compatible C' (Pass.act (Loss.cost p a d+l+t) (Q.law (Full.law A T j φ hc))))
local notation "P₁" => Kummer.working A φ hc left q
local notation "P₂" => Kummer.working A φ⁻¹ inv right u
local notation "killed" => Slot.killed A T j φ hc Q
local notation "n" => (1+(#I+1))
local notation "X" => Readings.projection q L₀ cx
local notation "Z" => Readings.projection u H cy
variable (θ : SAV.GK K →* Indices p a) (ht : IsLocallyConstant θ)
local notation "opp" => Reflect.locally θ ht
local notation "P₀" => Kummer.working A θ ht left q
local notation "Q₀" => Kummer.working A θ⁻¹ opp right u

def LocalReturns (site : Point) : Prop :=
  (Kummer.rule A θ ht site).Returns p (Q.one.back.comp Q.one.out) ∧
  (Kummer.rule A θ⁻¹ opp site).Returns p (Q.two.back.comp Q.two.out)

theorem residual (ret : LocalReturns A T j φ hc Q θ ht (point i)) :
    (X).Low f killed Z i (P₀ (point i)) (Q₀ (point i)) := by
  have lx := Kummer.from_return A θ ht i 1 (E^b) Q.one (power).forward q ret.1
  have ly := Kummer.from_return A θ⁻¹ opp i 1 (f).q Q.two (f).comm u ret.2
  rw [← funext (q.first L₀ cx)] at lx
  rw [← funext (u.first H cy)] at ly
  exact Projection.low_of_finite f killed X Z i (mixed A T j φ hc hd ctrl Q i θ ht) lx ly

theorem upper (ret : LocalReturns A T j φ hc Q φ hc (point i)) :
    (X).High f Z i (P₁ (point i)) (P₂ (point i)) :=
  high A T j φ hc hd ctrl Q i q u cx cy ret.1 ret.2

end QACorner.Lattice
#print axioms QACorner.Lattice.residual
#print axioms QACorner.Lattice.upper
