import MRField.Release.QAProbeLedgerLift

/-! The table after the actual homothety still comes from global
point cochains on every proper face. Record the relative loss of
the embedding to avoid paying the same exponent twice. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 8200
namespace QAProbe.Ledger
open MRField MRField.Sampling MRField.Phase QAInterp MRField.ChangeLattice
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Layout MRChecks.Directions
open scoped Classical
open QAProbe.Native QAProbe.Panel MRChecks.Power
attribute [local instance 5000] pieceAdd pieceModule

variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (F : r.Panel e.event) {Λ : Type} {W : Plan p l Λ}

local notation "π" => Coeff.pi p t
variable (P : QADuality.Piece A p t) (side : Bool) (c₀ : P.lattice) (B : ℕ)
    {R : Type} [AddCommGroup R] [Module (ZMod p) R]
    {L : Submodule (Coeff.O p t) ↥P.lattice}
    (ρ : MRChecks.Generators.Reduction (p := p) (Coeff.pi p t) L R)

open MRScout MRScout.Tower MRScout.Scalar MRField.Orbit
namespace Lift
variable {P ρ F side c₀ B} (C₀ : Lift P ρ)

def loss := C₀.toLat.loss - C₀.offset

theorem paid (x : P.lattice) :
    π^C₀.loss • C₀.up x ∈ LinearMap.range C₀.toLat.space.subtype := by
  have low : C₀.toLat.loss ≤ C₀.loss + C₀.offset := by unfold loss; omega
  have h : π^(C₀.loss + C₀.offset) • x ∈ C₀.toLat.space :=
    C₀.toLat.inside (weaken π low ⟨x,rfl⟩)
  have eq := congrArg (fun r : Coeff.O p t => r • x) (pow_add π C₀.loss C₀.offset)
  exact ⟨⟨_,h⟩,eq.trans (mul_smul _ _ _)⟩

variable {M n : ℕ} {j : Fin l} {ht : t ≤ m} {E : ByOption F} {Y : F.Matrix M}
    {u v : Fin l → Fin M} {J' : Finset (Fin l)}
    (T : ScaledTable F j ht E Y u v J' side P c₀ B n)

theorem pushed_trace : (C₀.pushed T).OnTrace P.lattice.subtype := by
  refine ⟨T.onTrace.inj,T.onTrace.equivariant,T.onTrace.reflects,?_⟩
  intro S hs
  exact Submodule.smul_mem _ (π^C₀.offset) (T.onTrace.global S hs)

end Lift
end QAProbe.Ledger
#print axioms QAProbe.Ledger.Lift.loss
#print axioms QAProbe.Ledger.Lift.paid
#print axioms QAProbe.Ledger.Lift.pushed_trace
