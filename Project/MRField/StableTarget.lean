import MRField.MatchedTests

/-! # Equivariance for the opposite image and the action on the integral target -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 12600
namespace MRField.FinitePair
open QADuality
attribute [local instance 5000] QAInterp.pieceAdd QAInterp.pieceModule
open MRField Orbit SAV QAInterp MRChecks.Power MRScout.Lattice
open scoped Classical
variable {k : Type} [Field k] [NumberField k] (A : SAV.AbVar k) {p a : ℕ} [hp : Fact p.Prime]
open MRChecks.Power MRChecks.Scored
local notation "G" => GK k
local notation "Y" => QAInterp.Trace A p a
local notation "V" => Change.fibre A p a k
local notation "X" => Tors A p a k
local notation "D" => Change.D A p a k
local notation "E" => param A p a k
local notation "R" => Coeff.O p a
local notation "ϖ" => Coeff.pi p a
local notation "ρ" => QAInterp.rep (pointAction A k) p a
local notation "γ" => untwisted (pointAction A k) p a
open AlgebraicGeometry OAI.NumberTheory.Transcendence MRScout.Abelian
variable {A} [Algebra k ℂ] {L : (group A).alg.X.Line}
    {T : AGp.Theta (group A) (Sp.pt (algebraMap k ℂ)) L}
    {j : AlgebraicClosure k →ₐ[k] ℂ}
local notation "Q" => Fraction.RatRing p (AddMonoid.End (Tors A p a k))
open MRScout MRScout.Tower MRScout.Reduction
namespace Matched
variable {u : Fraction.RatRing p (AddMonoid.End (Tors A p a k))}
    (P : Projection A T j u) (φ : GK k →* Indices p a) (hc : IsLocallyConstant φ)
    {t d : ℕ} (hd : 0 < d) (ctrl : Bounds.Control A T d)
    {s : ℕ} (I : Index P.first.operator s) (hi : I.Invariant (P.action φ hc))
local notation "F" => P.frame φ hc hd ctrl I hi
local notation "C" => P.chart φ hc hd ctrl I hi
local notation "b" => Loss.cost p a d + (P.l + s) + P.l
local notation "q₂" => componentReadings P.opposite
local notation "f" => Transfer.quotient C (Primary.Frame.pairing F) b
local notation "Z" => Transfer.lattice q₂ f
local notation "σ" => Transfer.move q₂ f
local notation "back" => Transfer.quotient_back C (Primary.Frame.pairing F) b
local notation "v₂" => Transfer.readings q₂ f back P.opposite.surjective
local notation "inv" => Reflect.locally φ hc
local notation "law" => Primary.Frame.law F (Full.law A T j φ hc)
local notation "β" => Pass.act b law

theorem chart_action (g : GK k) (x : P.second.e.range) :
    (C).iso ((P.opposite.action φ⁻¹ inv).act g x) = (F).act₂.act g ((C).iso x) := by
  obtain ⟨y,rfl⟩ := P.second.scale.onto x
  have e := (F).right.out g y
  rw [P.right_map] at e
  exact (congrArg (C).iso ((P.opposite.carries φ⁻¹ inv).out g y).symm).trans e

theorem transfer_act (g : GK k) (x : P.second.e.range) :
    (f).out ((P.opposite.action φ⁻¹ inv).act g x) = (β).act g ((f).out x) := by
  exact (congrArg (QACorner.radical (F).pairing b).out
    (chart_action P φ hc hd ctrl I hi g x)).trans
      ((QACorner.radical_carries law b).out g _)

theorem target_stable (g : GK k) (x : P.opposite.lattice) (hx : x ∈ Z) :
    P.opposite.representation g x ∈ Z := by
  have inside : scalar p a ((φ⁻¹) g)⁻¹ • P.opposite.representation g x ∈ Z := by
    change (f).out (P.opposite.component b x) = 0 at hx
    exact (congrArg (f).out (P.opposite.component_act φ⁻¹ inv g b x)).trans
      ((transfer_act P φ hc hd ctrl I hi g (P.opposite.component b x)).trans
        ((congrArg ((β).act g) hx).trans (map_zero _)))
  have e := (Z).smul_mem (scalar p a ((φ⁻¹) g)) inside
  rwa [← mul_smul,← map_mul,mul_inv_cancel,map_one,one_smul] at e

def opposite_work : Working P.opposite where
  space := Z
  stable := target_stable P φ hc hd ctrl I hi
  loss := b
  inside := Transfer.inside q₂ f

theorem at_action (g : GK k) (n : ℕ) (x : Z) :
    (v₂).value n (scalar p a ((φ⁻¹) g)⁻¹ • (opposite_work P φ hc hd ctrl I hi).rep g x) =
    (β).act g ((v₂).value n x) := by
  exact (congrArg (f).out (P.opposite.component_act φ⁻¹ inv g (n+b) x.val)).trans
    (transfer_act P φ hc hd ctrl I hi g (P.opposite.component (n+b) x.val))

end Matched
end MRField.FinitePair
#print axioms MRField.FinitePair.Matched.chart_action
#print axioms MRField.FinitePair.Matched.target_stable
#print axioms MRField.FinitePair.Matched.at_action
