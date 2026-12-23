import MRField.CommonChart
import MRField.StableTarget

/-! # A single quotient and residual pairing shared by all twists at a given index -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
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
    (ψ : GK k →* Indices p a) (hc' : IsLocallyConstant ψ) (hi' : I.Invariant (P.action ψ hc'))
local notation "F" => P.frame φ hc hd ctrl I hi
local notation "F'" => P.frame ψ hc' hd ctrl I hi'
local notation "C" => P.chart φ hc hd ctrl I hi
local notation "C'" => P.chart ψ hc' hd ctrl I hi'


structure Model (b : ℕ) where
  i : Coordinates P.second.operator I.operator
  J : Family I.operator (Additive (AlgebraicClosure k)ˣ)
  bound : MRScout.Tower.Bounded J b
  kill : ∀ z : level I.operator 1, p • z = 0

theorem Model.ext {b : ℕ} {M N : Model P I b}
    (hi : M.i = N.i) (hj : M.J = N.J) : M = N := by
  cases M
  cases N
  dsimp only at hi hj
  cases hi
  cases hj
  rfl

local notation "b₀" => Loss.cost p a d + (P.l + s) + P.l

def model : Model P I b₀ where
  i := C
  J := (F).pairing
  bound := (F).bound (Balanced.bound A T j φ hc hd ctrl)
  kill := MRScout.Lattice.Slot.killed A T j φ hc F

theorem same_model :
    model P φ hc hd ctrl I hi = model P ψ hc' hd ctrl I hi' :=
  Model.ext P I (same_chart P φ hc hd ctrl I hi ψ hc' hi')
    (same_pairing P φ hc hd ctrl I hi ψ hc' hi')

namespace Model
variable {P I} {b : ℕ} (M : Model P I b)

abbrev right := Reduction.parameter M.J b
def cover : Cover M.J M.right b := Reduction.quotient _ _ M.bound
def pass := Transfer.quotient M.i M.J b
abbrev space := Transfer.lattice (componentReadings P.opposite) M.pass
def mapTo := Transfer.move (componentReadings P.opposite) M.pass
def reads := Transfer.readings (componentReadings P.opposite) M.pass
  (Transfer.quotient_back M.i M.J b) P.opposite.surjective

theorem map_val (y : P.opposite.lattice) :
    (M.mapTo y).val = ϖ^b • y :=
  Transfer.move_val (componentReadings P.opposite) M.pass y

theorem peak {e r : ℕ} (N : Submodule (Coeff.O p a) ↥P.opposite.lattice)
    (floor : multiples ϖ r ↥P.opposite.lattice ≤ N)
    (live : ∃ z, z ∉ multiples ϖ (e+1) ↥P.opposite.lattice) :
    Nonempty (Peak N M.mapTo ϖ (b+r+e)) := by
  obtain ⟨z,hz⟩ := live
  exact peak_at N M.mapTo P.opposite.regular M.space.subtype Subtype.val_injective
    M.map_val floor hz

end Model
end Matched
end MRField.FinitePair
#print axioms MRField.FinitePair.Matched.same_model
#print axioms MRField.FinitePair.Matched.Model.peak
