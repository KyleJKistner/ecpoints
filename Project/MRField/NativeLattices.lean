import MRField.StandardPair
import MRField.Release.QAProbeShape

/-! # The actual two target lattices for a joint reading -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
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
    {s l colors e : ℕ} {Λ : Type}
    (D₀ : Data (Coeff.pi p a) s l colors Λ ↥P.direct.lattice ↥P.opposite.lattice)
    (z : Candidate (fun g => P.direct.representation g) (fun g => P.opposite.representation g) D₀ e)

local notation "L₁" => D₀.P z.T z.c z.B
local notation "L₂" => D₀.Q z.T z.c z.B
local notation "I" => workingIndex P.direct L₁ (s+1)
local notation "hi" => working_invariant P.direct L₁ z.first_stable φ hc (s+1)

local notation "W₁" => primary P D₀ z
local notation "M₀" => standard P hd ctrl D₀ z
local notation "W₂" => secondary P hd ctrl D₀ z
local notation "H" => division P D₀ z M₀
local notation "test₀" => fixed P hd ctrl D₀ z
local notation "bnd" => Loss.cost p a d + (P.l+(s+1)) + P.l
variable (x₀ : P.direct.lattice) (y₀ : P.opposite.lattice)

def firstReading : QAProbe.Native.Working A p a (test₀).X where
  P := P.direct
  shift := x₀
  h := 0
  U := L₁
  inc := (L₁).subtype
  inj := Subtype.val_injective
  ρ := (W₁).rep
  stable _ _ := rfl
  depth := s+1
  inside y := ⟨⟨_,(W₁).inside (show ϖ^(s+1) • y ∈ multiples ϖ (s+1) _ from ⟨y,rfl⟩)⟩,rfl⟩
  M := _
  δ := (I).operator
  q := baseRead P D₀ z
  ξ := AddEquiv.refl _

def secondReading : QAProbe.Native.Working A p a (test₀).Y where
  P := P.opposite
  shift := y₀
  h := (H).h
  U := (M₀).space
  inc := (M₀).space.subtype
  inj := Subtype.val_injective
  ρ := (W₂).rep
  stable _ _ := rfl
  depth := bnd
  inside y := ⟨(M₀).mapTo y,(M₀).map_val y⟩
  M := _
  δ := (M₀).right
  q := (M₀).reads
  ξ := AddEquiv.refl _

variable (v : z.View) {m : ℕ} (ht : a ≤ m)

def shape : QAProbe.Native.Shape A m a (v.plan test₀) where
  z := v.z
  o := v.o
  z_out := v.z_out
  o_out := v.o_out
  diff := v.different
  ht := ht
  sign := false
  left := firstReading P hd ctrl D₀ z x₀
  right := secondReading P hd ctrl D₀ z y₀

end Matched
end MRField.FinitePair
#print axioms MRField.FinitePair.Matched.firstReading
#print axioms MRField.FinitePair.Matched.secondReading
#print axioms MRField.FinitePair.Matched.shape
