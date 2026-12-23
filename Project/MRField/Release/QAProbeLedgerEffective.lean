import MRField.Release.QACornerEffective
import MRField.Release.QACornerHybridScaled
import MRField.Release.QADualityPiece

/-! Windows on any effective constituent followed by a map with
the prescribed power on return. This applies both to the chosen
working index and to the actual opposite quotient, without changing
its chart to a canonical twist. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9400
namespace QAProbe.Ledger
open Finset MRField MRField.Arch MRField.Orbit MRField.LiftGap MRScout.Lattice SAV
open OAI.NumberTheory.Transcendence Arith QACorner QACorner.Kummer
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {A : AbVar K}
    {p t : ℕ} [Fact p.Prime] (P : QADuality.Piece A p t)
    (φ : SAV.GK K →* Indices p t) (hc : IsLocallyConstant φ)
    {N : Type} [AddCommGroup N] {E : AddMonoid.End N} {l : ℕ}
    {β : DiscreteAction (SAV.GK K) N}
    (f : Scale P.proj.operator E l)
    (turn : ∀ x, f.back (f.out x) = (P.proj.operator^l) x)
    (act : Carries (P.proj.scale.comp f) (Primary.action p (Change.model A φ hc)) β)
    {ι U : Type} [DecidableEq ι] [AddCommGroup U] [Module (Coeff.O p t) U]
    {z : ι} {J : Finset ι} {F : Facets (Coeff.pi p t) z J (SAV.GK K) U}
    (q : Readings (Coeff.pi p t) U E) (stable : β.stable E)
    (compat : q.Compatible F β)
    (S : Set (FinPlace (number K))) (o e : Point)

local notation "out" => P.proj.scale.comp f
local notation "ram" => ramified p t (pointAction A K) φ hc
local notation "height" => 1+(J.card+1)

include turn in
theorem preserves (i : Point) :
    (original A φ hc i).Preserves ((out).back.comp (out).out) :=
  LocalRule.round_trip P.proj.scale f turn
    (LocalRule.preserved ram (Kummer.effective A φ hc i P.effective))

def gapWindow (odd : 2 < p) (complete : q.Complete) (ok : Outside A φ S o e)
    {r m : ℕ} (gap : MRChecks.Windows.free (Change.excluded A φ hc) r m)
    (enough : P.l+l+height ≤ m) (room : r+(P.l+l)+2 ≤ #J) :
    (q.projection stable compat).Window o e (conditionsOn A φ hc S o e out q) :=
  scaledOn A φ hc out act q compat S o e odd complete ok
    (fun _ _ => preserves P φ hc f turn _) gap enough room

end QAProbe.Ledger
#print axioms QAProbe.Ledger.preserves
#print axioms QAProbe.Ledger.gapWindow
