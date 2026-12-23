import MRField.Release.ScoutLatSummand
import MRField.Release.ScoutDigitSystem
import MRField.Release.ScoutDigitPhase

/-!
# Link the chosen summand directly to the corner and parity checks

The mod-p exponent is supplied by the cyclotomic relation, and
equivariance by the descended pairing. The actual slot spaces, differential
equations and local comparisons still have to be provided.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 7600
namespace MRScout.Lattice.Slot
open MRField Orbit MRScout.Normal MRScout.Abelian MRScout.Tower MRScout.Reduction
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp
open OAI.NumberTheory.Transcendence.Arith.CentralLift
open scoped Classical
variable {k K : Type} [Field k] [Field K] [NumberField K] [Algebra k K] [Algebra k ℂ]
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
variable {M : Type} [AddCommGroup M] {E : AddMonoid.End M}
  (Q : Primary.Frame (Orbit.ramified p a (pointAction A K) φ hc)
    (twist (LastStep p a) (pointAction A K) φ⁻¹ (Reflect.locally φ hc))
    (Balanced.form A T j φ hc) E l t)
local notation "F₀" => parameter (Primary.Frame.pairing Q) b
local notation "Y" => Target (Primary.Frame.pairing Q) b
local notation "f" => Primary.Frame.cover Q bd
local notation "cov" => Primary.Frame.law Q base
local notation "τ₂" => Pass.act b cov
open MRScout.Scalar MRChecks.Cochains MRChecks.Bipair
local notation "χ" => spin (F := K) (L := AlgebraicClosure K)
local notation "H" => Pass.stable b cov
local notation "L₀" => Pass.Law.left cov

omit [NumberField K] in
include Q in
theorem killed (x : level E 1) : p • x = 0 :=
  Digit.first_level (Q.ramified poly_trace) x

omit [NumberField K] in
theorem equivariant :
    letI := Digit.units χ
    letI := Scalar.action (level.action r L₀)
    letI := Scalar.action (level.action r H)
    Equivariant G (pair f r) :=
  fun g x y => (Pass.equivariant cov (Q.bound bd) g x.val y.val x.property y.property).symm

local notation "h" => killed A T j φ hc Q

def system {q : ℕ} (V : Residue.slots f h q)
    (left : Set (Fin q) → Set (Fin q) → ℕ) : System p q :=
  Residue.system f h V left

theorem either {q : ℕ} (V : Residue.slots f h q)
    (left : Set (Fin q) → Set (Fin q) → ℕ) (R S : Set (Fin q))
    (odd : (2 : ZMod p) ≠ 0) (gen : generates (system A T j φ hc hd ctrl Q V left) R S) :
    detected (system A T j φ hc hd ctrl Q V left) R S 0 ∨
    detected (system A T j φ hc hd ctrl Q V left) R S 1 :=
  Residue.either f h V left R S odd gen

open MRField.Arch MRScout.UnitLocal ECPoints.Global
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local

variable {ℓ q : ℕ} [Fact ℓ.Prime] [Fact q.Prime]
  (ι : qbar →+* Qpbar ℓ) (κ : qbar →+* Qpbar q)
local notation "K₀" => number K

theorem phase {n : ℕ} (δ : G → level E (1+n)) (y : G → level F₀ (1+n))
    (B₂ : G → G → ZMod p) (odd : 2 < p) (eqs : Digit.Equations f h L₀ H δ y B₂)
    (ne : finPlace K₀ ι ≠ finPlace K₀ κ) {old fresh : ZMod p}
    (first : AnyPlace.term ι (Across.archive (Digit.corrected f H δ y B₂)) (-1) old) (second : AnyPlace.term κ (Across.archive (Digit.corrected f H δ y B₂)) 1 fresh)
    (away : ∀ v, v ≠ finPlace K₀ ι → v ≠ finPlace K₀ κ →
      AnyPlace.zeroAt v (Across.archive (Digit.corrected f H δ y B₂)) ∨
        unramified (pointAt v) (Across.archive (Digit.corrected f H δ y B₂))) :
    fresh - old = 0 :=
  Digit.phase f h L₀ H δ y B₂ ι κ Nat.one_pos odd eqs ne first second away

end MRScout.Lattice.Slot
#print axioms MRScout.Lattice.Slot.equivariant
#print axioms MRScout.Lattice.Slot.either
#print axioms MRScout.Lattice.Slot.phase
