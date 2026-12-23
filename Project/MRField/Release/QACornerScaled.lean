import MRField.Release.QACornerMatch
import MRField.Release.QACornerRule
import MRField.Release.QACornerReturn

/-!
# The window on a working summand, from the original excluded lengths

The comparison is constructed here. The input concerns only the local
returns, and the numerical inequalities include the known scale cost.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 8500
namespace QACorner
open Finset MRField MRField.Orbit MRField.LiftGap MRScout.Lattice SAV

section transport
variable {A G M N V : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup V]
    [Group G] [TopologicalSpace G]
    {D : AddMonoid.End M} {E : AddMonoid.End N} {F : AddMonoid.End V}
    {ρ : DiscreteAction G M} {p e l c : ℕ} (r : Ramified ρ D p e)
    {d : LocalRule D A}

theorem LocalRule.preserved {R : AddMonoid.End (AddCommGroup.primaryComponent M p)}
    (h : d.Returns p R) : (d.primary r).Preserves R :=
  fun n x k a => h n x k a

theorem LocalRule.round_trip (s : Scale D E l) (t : Scale E F c)
    (turn : ∀ x, t.back (t.out x) = (E^c) x)
    (h : d.Preserves (s.back.comp s.out)) :
    d.Preserves ((s.comp t).back.comp (s.comp t).out) := by
  intro n x k a
  have keep (j : ℕ) : (pointwise D ^ j) ((s.back.comp s.out) ∘ x) ∈ d.test := by
    induction j with
    | zero => rw [pow_zero]; exact h n x k a
    | succ j ih => rw [pow_succ',end_mul]; exact d.closed _ ih
  have eq : ((s.comp t).back.comp (s.comp t).out) ∘ x =
      (pointwise D ^ c) ((s.back.comp s.out) ∘ x) := by
    funext i
    rw [pointwise_power]
    change s.back (t.back (t.out (s.out (x i)))) = (D^c) (s.back (s.out (x i)))
    rw [turn,s.back_pow]
  exact (congrArg (fun z => z ∈ d.test) eq).mpr (keep c)

end transport

namespace Kummer
variable {K : Type} [Field K] [NumberField K] (A : AbVar K)
    {p t : ℕ} [Fact p.Prime] (φ : GK K →* Indices p t) (hc : IsLocallyConstant φ)
    {N : Type} [AddCommGroup N] {E : AddMonoid.End N} {l : ℕ}
    {β : DiscreteAction (GK K) N}
    (s : Scale (Primary.operator p (Change.D A p t K)) E l)
    (act : Carries s (Primary.action p (Change.model A φ hc)) β)
    {ι U : Type} [DecidableEq ι] [AddCommGroup U] [Module (Coeff.O p t) U]
    {z : ι} {J : Finset ι} {F : Facets (Coeff.pi p t) z J (GK K) U}
    (q : Readings (Coeff.pi p t) U E) (compat : q.Compatible F β) (a b : Point)
local notation "ram" => ramified p t (pointAction A K) φ hc
local notation "L" => Primary.stable p (Ramified.stable ram)
local notation "height" => (1+(#J+1))

abbrev projected (i : Point) := (original A φ hc i).push s.out s.forward

abbrev working : Point.Conditions K (Coeff.O p t) U := fun i =>
  q.condition (projected A φ hc s i)

def scaled (odd : 2 < p) (complete : q.Complete)
    (ret : ∀ i ∈ Point.places K a b,
      (original A φ hc i).Preserves (s.back.comp s.out))
    {r m : ℕ} (gap : MRChecks.Windows.free (Change.excluded A φ hc) r m)
    (enough : l+height ≤ m) (room : r+l+2 ≤ #J) :
    (q.projection (act.stable L) compat).Window a b (working A φ hc s q) := by
  let := Change.finite_ker A φ hc
  let same := matchHost A φ hc a b odd
  let := same.finite
  have gap' : MRChecks.Windows.free (lengths (operator A φ hc a b)) r m := by
    rw [← same.lengths_eq]
    exact gap
  exact q.window (act.stable L) compat a b (projected A φ hc s) complete
    (operator A φ hc a b)
    (LocalRule.compare (maps (K := K) a b) (fun i => original A φ hc i.val)
      L s act (Primary.exhausts ram) (fun i => ret i.val i.property))
    gap' enough room

end Kummer
end QACorner
#print axioms QACorner.LocalRule.preserved
#print axioms QACorner.LocalRule.round_trip
#print axioms QACorner.Kummer.scaled
