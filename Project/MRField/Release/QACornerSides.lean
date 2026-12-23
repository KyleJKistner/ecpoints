import MRField.Release.QACornerScaled
import MRField.Release.QACornerWitness
import MRField.Release.QACornerFactors
import MRField.Release.QACornerLattice

/-!
# The working scales give the tests of the balanced lattice

On the first side apply the indicated power after projection.
On the second side pass to the radical quotient. The two finite test
witnesses are on the original geometric twists.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7800000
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

omit [NumberField K] in
theorem left_carries : Carries left (Primary.action p τ) Q.act₁ :=
  Q.left.comp (powered_carries _ _ L₀)

omit [NumberField K] in
theorem right_carries : Carries right (Primary.action p σ) τ₂ :=
  Q.right.comp (radical_carries cov b)

variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module (Coeff.O p a) V] [Module (Coeff.O p a) W]
    (q : Readings (Coeff.pi p a) V E)
    (u : Readings (Coeff.pi p a) W (parameter Q.pairing (Loss.cost p a d+l+t)))

theorem first_values (h : ret₁) :
    Projection.LocalValues i (q.cut r) (Kummer.working A φ hc left q (point i))
      (first A T j φ hc r (d := d) Q i) :=
  Kummer.from_return A φ hc i r (E^b) Q.one (powered (Family.onto (Primary.Frame.pairing Q)) b).forward q h

theorem second_values (h : ret₂) :
    Projection.LocalValues i (u.cut r) (Kummer.working A φ⁻¹ inv right u (point i))
      (second A T j φ hc r hd ctrl Q i) :=
  Kummer.from_return A φ⁻¹ inv i r (f).q Q.two (f).comm u h

end QACorner.Lattice
#print axioms QACorner.Lattice.left_carries
#print axioms QACorner.Lattice.right_carries
#print axioms QACorner.Lattice.first_values
#print axioms QACorner.Lattice.second_values
