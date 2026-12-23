import MRField.Release.QACornerSides

/-!
# Both local cup comparisons on the working lattices

The upper precision uses the powers and quotient of the actual cover.
The residual precision permits different actions coinciding on the first
digit at this place. Only the cochain on the second side is acted upon.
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

open Finset
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module (Coeff.O p a) V] [Module (Coeff.O p a) W]
    (q : Readings (Coeff.pi p a) V E)
    (u : Readings (Coeff.pi p a) W (parameter Q.pairing (Loss.cost p a d+l+t)))
    {ι : Type} [DecidableEq ι] {z : ι} {I : Finset ι}
    {C : Facets (Coeff.pi p a) z I (SAV.GK K) V}
    {C' : Facets (Coeff.pi p a) z I (SAV.GK K) W}
local notation "P₁" => Kummer.working A φ hc left q (point i)
local notation "P₂" => Kummer.working A φ⁻¹ inv right u (point i)
local notation "killed" => Slot.killed A T j φ hc Q
local notation "n" => (1+(#I+1))

theorem high (cx : q.Compatible C Q.act₁) (cy : u.Compatible C' τ₂)
    (hx : ret₁) (hy : ret₂) :
    (q.projection L₀ cx).High f (u.projection H cy) i P₁ P₂ :=
  Projection.high_of_finite f (q.projection L₀ cx) (u.projection H cy) i
    (finite A T j φ hc n hd ctrl Q i)
    (first_values A T j φ hc n (d := d) Q i q hx)
    (second_values A T j φ hc n hd ctrl Q i u hy)

theorem low {α : DiscreteAction (SAV.GK K) M}
    {β : DiscreteAction (SAV.GK K) Y} {L' : α.stable E} {H' : β.stable F}
    (X : Projection C L') (Z : Projection C' H')
    (cx : ∀ x, X.red x = q.cut 1 x) (cy : ∀ y, Z.red y = u.cut 1 y)
    (act : ∀ (g : localGal K₀ i) (y : level F 1),
      (level.action 1 H).act (localMap (k := K) i g) y =
        (level.action 1 H').act (localMap (k := K) i g) y)
    (hx : ret₁) (hy : ret₂) : X.Low f killed Z i P₁ P₂ := by
  have lx := first_values A T j φ hc 1 (d := d) Q i q hx
  have ly := second_values A T j φ hc 1 hd ctrl Q i u hy
  rw [← funext cx] at lx
  rw [← funext cy] at ly
  apply Projection.low_of_finite f killed X Z i _ lx ly
  intro x y ex ey
  obtain ⟨m,hm,em⟩ := finite A T j φ hc 1 hd ctrl Q i x y ex ey
  refine ⟨m,hm,fun g h => ?_⟩
  rw [em]
  exact congrArg (fun digit : level F 1 => MRScout.UnitLocal.emb i (Across.send K (MRScout.Scalar.pair f 1
    (x (localMap (k := K) i g)) digit).toMul)) (act g (y (localMap (k := K) i h)))

end QACorner.Lattice
#print axioms QACorner.Lattice.high
#print axioms QACorner.Lattice.low
