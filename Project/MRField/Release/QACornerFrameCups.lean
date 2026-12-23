import MRField.Release.QACornerCups
import MRField.Release.QACornerLoci

/-! # The two finite cup tests for the actual paired lattices -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2250000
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
  {ι : Type} [DecidableEq ι] {z : ι} {I : Finset ι}
  (η : Finset ι → SAV.GK K →* Indices p a)
  (hc : IsLocallyConstant (η (insert z I))) (ht : IsLocallyConstant (η ∅))
local notation "φ" => η (insert z I)
local notation "θ" => η ∅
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
  (Q : Primary.Frame (Orbit.ramified p a (pointAction A K) (η (insert z I)) hc)
    (twist (LastStep p a) (pointAction A K) (η (insert z I))⁻¹ (Reflect.locally (η (insert z I)) hc))
    (Balanced.form A T j (η (insert z I)) hc) E l t)
local notation "F" => parameter (Primary.Frame.pairing Q) b
local notation "Y" => Target (Primary.Frame.pairing Q) b
local notation "f" => Primary.Frame.cover Q bd
local notation "cov" => Primary.Frame.law Q base
local notation "τ₂" => Pass.act b cov
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
variable {prime : Nat.Primes} (i : qbar →+* Qpbar prime.val)
local notation "K₀" => Arch.number K
local notation "H" => Pass.stable b cov
local notation "L₀" => Pass.Law.left cov

local notation "π" => Coeff.pi p a
local notation "inv" => Reflect.locally φ hc
local notation "power" => powered (Family.onto (Primary.Frame.pairing Q)) b
local notation "quot" => radical (Primary.Frame.pairing Q) b
local notation "left" => Scale.comp (Primary.Frame.one Q) power
local notation "right" => Scale.comp (Primary.Frame.two Q) quot
open Finset
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module (Coeff.O p a) V] [Module (Coeff.O p a) W]
    (q : Readings (Coeff.pi p a) V E)
    (u : Readings (Coeff.pi p a) W (parameter Q.pairing (Loss.cost p a d+l+t)))
    {C : Facets (Coeff.pi p a) z I (SAV.GK K) V}
    {C' : Facets (Coeff.pi p a) z I (SAV.GK K) W}
    (cx : q.Compatible C Q.act₁)
    (cy : u.Compatible C' (Pass.act (Loss.cost p a d+l+t) (Q.law (Full.law A T j (η (insert z I)) hc))))
local notation "P₁" => Kummer.working A φ hc left q
local notation "P₂" => Kummer.working A φ⁻¹ inv right u
local notation "killed" => Slot.killed A T j φ hc Q
local notation "n" => (1+(#I+1))
local notation "X" => Readings.projection q L₀ cx
local notation "Z" => Readings.projection u H cy

local notation "opp" => Reflect.locally θ ht
local notation "P₀" => Kummer.working A θ ht left q
local notation "Q₀" => Kummer.working A θ⁻¹ opp right u
local notation "site" => point i
local notation "res" => localMap (k := K) i
local notation "dep" => (1+max (l+b) (t+b))

local notation "ρ" => LocalReturns (M := M) (E := E) (l := l) (t := t) A T j φ hc Q
theorem cups (v : Point) (hi : ρ φ hc v) (lo : ρ θ ht v) :
    Sites.Cups A η hc ht f killed left right q u X Z v := by
  exact ⟨upper (M := M) (E := E) (l := l) (t := t) A T j φ hc hd ctrl Q v.2 q u cx cy hi,
    residual (M := M) (E := E) (l := l) (t := t) A T j φ hc hd ctrl Q v.2 q u cx cy φ hc hi,
    residual (M := M) (E := E) (l := l) (t := t) A T j φ hc hd ctrl Q v.2 q u cx cy θ ht lo⟩

end QACorner.Lattice
#print axioms QACorner.Lattice.cups
