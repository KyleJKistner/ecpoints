import MRField.Release.QAInterpMarkedLabel
import MRField.Release.QADualityFaces

/-! A label records the common active pair and the two embedded readings.
The rule is supplied by the actual §2 projection family. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 8000
namespace QAInterp
attribute [local instance 5000] pieceAdd pieceModule
open MRField Orbit SAV QADuality MRScout.Lattice
open AlgebraicGeometry OAI.NumberTheory.Transcendence MRScout.Abelian
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k} {p t : ℕ} [hp : Fact p.Prime]
    {I : Type}
    (pieces : I → Bool → QADuality.Piece A p t)
    (label : Character k → Option I) (value : Character k → Bool → GK k → QAInterp.Trace A p t)

structure LabelRule (m : ℕ) : Prop where
  present : ∀ χ, atLayer A p t (m+1) χ → ∃ i, label χ = some i
  active : ∀ χ i, label χ = some i → ∀ b, (pieces i b).Active m b χ
  full : ∀ χ i, label χ = some i → ∀ b,
    value χ b = (pieces i b).coeCochain ((pieces i b).value m b χ)

variable {pieces label value} {m l M d n : ℕ}
    (R : LabelRule pieces label value m) {i : I} {w v : Fin l → Fin M} {χ ξ : Character k}
    (τ : Fin l → Fin M → GK k) (lists : Bool → Fin d → GK k)

include R in
theorem LabelRule.read (e : label χ = some i)
    (eq : markedLabel label value τ lists n w χ = markedLabel label value τ lists n v ξ)
    (b : Bool) :
    color (Coeff.pi p t) τ (lists b) n w ((pieces i b).value m b χ) =
    color (Coeff.pi p t) τ (lists b) n v ((pieces i b).value m b ξ) := by
  have e' : label ξ = some i := (congrArg Prod.fst eq.symm).trans e
  apply ((pieces i b).color_iff τ (lists b) _ _ _ _).mp
  rw [← R.full _ _ e b,← R.full _ _ e' b]
  exact congrFun (congrArg Prod.snd eq) b

variable [Algebra k ℂ] {L : (group A).alg.X.Line}
    {T : AGp.Theta (group A) (Sp.pt (algebraMap k ℂ)) L}
    {j₀ : AlgebraicClosure k →ₐ[k] ℂ} [Fintype I]
    {u₀ : I → QADuality.Fraction.RatRing p (AddMonoid.End (Tors A p t k))}
    (P : ∀ i, QADuality.Projection A T j₀ (u₀ i))

theorem choice_rule (hT : T.Positive)
    (hx : ∀ i, u₀ i ∈ QADuality.generated A p t k) (one : ∑ i, u₀ i = 1) (m : ℕ) :
    LabelRule (QADuality.Choice.side P) (QADuality.Choice.label P m) (QADuality.Choice.full P m) m :=
  ⟨fun _ h => QADuality.Choice.present P hT hx one h,
    fun _ _ h => QADuality.Choice.label_spec P h,fun _ _ h => QADuality.Choice.full_eq P h⟩

end QAInterp
#print axioms QAInterp.LabelRule.read
#print axioms QAInterp.choice_rule
