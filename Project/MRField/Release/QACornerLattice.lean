import MRField.Release.QACornerFinite
import MRField.Release.QACornerCompletion
import MRField.Release.ScoutLatFinite

/-!
# The actual lattice pairing and cups at a single selected lift

The arithmetic tests live over the completion compatible with the
chosen prolongation. No simultaneous system of local lifts is used.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5850000
set_option maxRecDepth 9500
namespace QACorner.Lattice
open MRScout MRScout.Lattice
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
local notation "F" => parameter (Primary.Frame.pairing Q) b
local notation "Y" => Target (Primary.Frame.pairing Q) b
local notation "f" => Primary.Frame.cover Q bd
local notation "cov" => Primary.Frame.law Q base
local notation "τ₂" => Pass.act b cov
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
variable {ℓ : ℕ} [Fact ℓ.Prime] (i : qbar →+* Qpbar ℓ)
local notation "K₀" => Arch.number K
local notation "v" => PlaceMap.place K₀ i
local notation "w" => completion k K i
local notation "H" => Pass.stable b cov
local notation "L₀" => Pass.Law.left cov

def first (x : G → level E r) : Prop :=
  letI := Selected.scalars k K
  MRScout.Lattice.Place.first A T j φ hc (d := d) Q w (fun g => (x g).val)

def second (y : G → level F r) : Prop :=
  letI := Selected.scalars k K
  MRScout.Lattice.Place.second A T j φ hc hd ctrl Q w (fun g => (y g).val)

theorem finite : Projection.FiniteCup («H» := H) f i r
    (first A T j φ hc r (d := d) Q i) (second A T j φ hc r hd ctrl Q i) := by
  intro x y hx hy
  apply completion_test k K i
  let := Selected.scalars k K
  exact MRScout.Lattice.Place.on_lift A T j φ hc r hd ctrl Q w (Embed.place v)
    (fun g => (x g).val) (fun g => (y g).val) (fun g => (x g).property)
    (fun g => (y g).property) hx hy

omit [NumberField K] in
theorem paired : Paired f L₀ H r :=
  fun g x y => (Pass.equivariant cov (Q.bound bd) g x.val y.val x.property y.property).symm

end QACorner.Lattice
#print axioms QACorner.Lattice.finite
#print axioms QACorner.Lattice.paired
