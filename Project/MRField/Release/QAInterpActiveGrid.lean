import MRField.Release.QAInterpPiece

/-! Reduction of a normalized grid to the original detecting list on the full trace. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 290000
set_option maxRecDepth 7800
namespace QAInterp
open MRField MRField.Orbit MRChecks.Power SAV Finset
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k} {p t m l M n d : ℕ}
    [hp : Fact p.Prime] (P : QADuality.Piece A p t) (F : Grid k p m t l M)
    (u v : Fin l → Fin M) (side : Bool) (j : Fin l) (J : Finset (Fin l)) (c₀ : P.lattice)
    {W : Type} (places : W → Set (GK k)) (ψ : W → GK k → Indices p t)
    (I : Set (GK k)) (τ : Fin l → Fin M → GK k) (list : Fin d → GK k)
local notation "π" => Coeff.pi p t
local notation "D" => insert j J
local notation "X" => P.values side F u v

/- Short names for the existing instances keep local typeclass search
from unfolding the scheme structure of the trace points. -/
omit [NumberField k] in
abbrev pieceAdd : AddCommGroup ↥P.lattice := inferInstance

attribute [local instance 5000] pieceAdd

omit [NumberField k] in
abbrev pieceModule : Module (Coeff.O p t) ↥P.lattice := inferInstance

attribute [local instance 5000] pieceModule

theorem active_grid (out : j ∉ J) (prec : #D ≤ n)
    (active : ∀ S ⊂ D, P.Active m side (F.χ (vertex u v S)))
    (mono : ∀ H ⊂ D, QAInterp.Mono (T := ↥P.lattice) π τ list u v H X n)
    (detect : Detects π (actionOn A p t) (conditions A places ψ) I list)
    (loc : ∀ S ⊂ D, LocalData A F u v side places ψ I τ S) :
    Nonempty (Cut (V := ↥P.lattice) F u v side P.representation X c₀ j J) ∧
    ∀ S ⊂ D, ∀ i a, vertex u v S i ≠ a → X S (τ i a) = 0 :=
  And.intro (cut_exists (V := ↥P.lattice) F u v side P.representation X c₀ j J out P.regular
    (P.localTests places ψ) I τ list (P.detects places ψ I detect) prec mono
    (fun S hs => P.good side F u v places ψ I τ S (active S hs) (loc S hs)))
    (fun S hs => (P.good side F u v places ψ I τ S (active S hs) (loc S hs)).2.2.2)

end QAInterp
#print axioms QAInterp.active_grid
