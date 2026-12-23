import MRField.Release.ScoutLatPlace
import MRField.Release.ScoutLatDigits

/-!
# Arithmetic vanishing for the selected summand

The pointwise tests include global lifts whose returns satisfy the
existing MRField local conditions. They also allow unrelated lifts
at different places, or at different local group elements.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8600
namespace MRScout.Lattice.Place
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
variable {B : Type} [Field B] [Algebra k B] (w : SAV.Lift k K B)
local notation "ψ" => φ.comp w.res
local notation "hψ" => Change.local_char w φ hc
local notation "τ₀" => Change.model A ψ hψ
local notation "σ₀" => Change.model A (ψ)⁻¹ (Reflect.locally ψ hψ)
local notation "ι" => Change.embed A p a w
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local

omit [NumberField K] in
theorem from_first (x z : G → M) (eq : ∀ g, (E^b) (z g) = x g)
    (test : (fun g => j₀ (Q.one.back (z g))) ∈ Change.test A φ hc w) :
    first A T j φ hc (d := d) Q w x := by
  obtain ⟨pt,hpt⟩ := test
  exact ⟨pt,fun g => ⟨z (w.res g),eq _,(congrFun hpt g).symm⟩⟩

omit [NumberField K] in
theorem from_second (y : G → Y) (z : G → M) (eq : ∀ g, (f).q (z g) = y g)
    (test : (fun g => j₀ (Q.two.back (z g))) ∈
      Change.test A φ⁻¹ (Reflect.locally φ hc) w) :
    second A T j φ hc hd ctrl Q w y := by
  obtain ⟨pt,hpt⟩ := test
  exact ⟨pt,fun g => ⟨z (w.res g),eq _,(congrFun hpt g).symm⟩⟩

variable {ℓ : ℕ} [Fact ℓ.Prime] (i : qbar →+* Qpbar ℓ)
local notation "K₀" => Arch.number K
local notation "v" => PlaceMap.place K₀ i
local notation "H" => Pass.stable b cov

theorem finite (x : G → level E r) (y : G → level F r)
    (tx : letI := Selected.scalars k K
          ∀ j' : SAV.Lift k K K₀, first A T j φ hc (d := d) Q (((v).lift k).comp j')
            (fun g => (x g).val))
    (ty : letI := Selected.scalars k K
          ∀ j' : SAV.Lift k K K₀, second A T j φ hc hd ctrl Q (((v).lift k).comp j')
            (fun g => (y g).val)) :
    UnitLocal.trivialAt i (Across.archive (Digit.upper (r := r) (n := 0) f H x y)) := by
  apply Across.atPlace i k
  let := Selected.scalars k K
  intro j'
  exact on_lift A T j φ hc r hd ctrl Q (((v).lift k).comp j') (Embed.place v)
    (fun g => (x g).val) (fun g => (y g).val)
    (fun g => (x g).property) (fun g => (y g).property) (tx j') (ty j')

theorem allowed (x : G → level E r) (y : G → level F r)
    (z z' : G → M) (ex : ∀ g, (E^b) (z g) = (x g).val)
    (ey : ∀ g, (f).q (z' g) = (y g).val)
    (tx : (fun g => j₀ (Q.one.back (z g))) ∈ Change.allowed A φ hc)
    (ty : (fun g => j₀ (Q.two.back (z' g))) ∈ Change.allowed A φ⁻¹ (Reflect.locally φ hc)) :
    UnitLocal.trivialAt i (Across.archive (Digit.upper (r := r) (n := 0) f H x y)) := by
  apply finite A T j φ hc r hd ctrl Q i x y
  · let := Selected.scalars k K
    intro j'
    exact from_first A T j φ hc Q (((v).lift k).comp j') _ z ex (tx.2 _ j' v)
  · let := Selected.scalars k K
    intro j'
    exact from_second A T j φ hc hd ctrl Q (((v).lift k).comp j') _ z' ey (ty.2 _ j' v)

end MRScout.Lattice.Place
#print axioms MRScout.Lattice.Place.from_first
#print axioms MRScout.Lattice.Place.from_second
#print axioms MRScout.Lattice.Place.finite
#print axioms MRScout.Lattice.Place.allowed
