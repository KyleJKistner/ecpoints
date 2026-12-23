import MRField.Release.QACornerHybridMatch

/-! # The same arithmetic window with unramified cochains outside

The return condition is needed only at the retained list and the two
marks. The comparison on global cycles uses the original host lengths.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 8500
namespace QACorner.Kummer
open Finset MRField MRField.Arch MRField.Orbit MRField.LiftGap MRScout.Lattice SAV
open OAI.NumberTheory.Transcendence Arith
variable {K : Type} [Field K] [NumberField K] (A : AbVar K)
    {p t : ℕ} [Fact p.Prime] (φ : SAV.GK K →* Indices p t) (hc : IsLocallyConstant φ)
    {N : Type} [AddCommGroup N] {E : AddMonoid.End N} {l : ℕ}
    {β : DiscreteAction (SAV.GK K) N}
    (s : Scale (Primary.operator p (Change.D A p t K)) E l)
    (act : Carries s (Primary.action p (Change.model A φ hc)) β)
    {ι U : Type} [DecidableEq ι] [AddCommGroup U] [Module (Coeff.O p t) U]
    {z : ι} {J : Finset ι} {F : Facets (Coeff.pi p t) z J (SAV.GK K) U}
    (q : Readings (Coeff.pi p t) U E) (compat : q.Compatible F β)
    (S : Set (FinPlace (number K))) (o e : Point)
local notation "ram" => ramified p t (pointAction A K) φ hc
local notation "L" => Primary.stable p (Ramified.stable ram)
local notation "height" => (1+(#J+1))

def scaledOn (odd : 2 < p) (complete : q.Complete) (ok : Outside A φ S o e)
    (ret : ∀ i, Keep S o e i → (original A φ hc i).Preserves (s.back.comp s.out))
    {r m : ℕ} (gap : MRChecks.Windows.free (Change.excluded A φ hc) r m)
    (enough : l+height ≤ m) (room : r+l+2 ≤ #J) :
    (q.projection (act.stable L) compat).Window o e (conditionsOn A φ hc S o e s q) := by
  let := Change.finite_ker A φ hc
  let same := matchCombined A φ hc S o e odd ok
  let := same.finite
  have gap' : MRChecks.Windows.free (lengths (combinedOp A φ hc S o e)) r m := by
    rw [← same.lengths_eq]
    exact gap
  exact q.window (act.stable L) compat o e (projectedHybrid A φ hc S o e s) complete
    (combinedOp A φ hc S o e)
    (LocalRule.compare (maps (K := K) o e) (fun i => hybrid A φ hc S o e i.val)
      L s act (Primary.exhausts ram)
      (fun i => hybrid_preserved A φ hc S o e i.val (ret i.val)))
    gap' enough room

end QACorner.Kummer
#print axioms QACorner.Kummer.scaledOn
