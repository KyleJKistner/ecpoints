import MRField.Release.QAInterpNativeDivision
import MRField.Release.QAInterpNativeInterpolant
import MRField.Release.QACornerAdjustment

/-! A realization in an equivariant lattice supplies the native §6
adjustment whenever the projection acts by the prescribed power there.
The corresponding normalized polynomial is the given realization. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 8400
namespace QAInterp.Cut
open MRField Orbit SAV MRScout.Lattice MRChecks.Power MRChecks.Interpolation Finset
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {p t m l M h e : ℕ} [hp : Fact p.Prime]
    {F : Grid k p m t l M} {u v : Fin l → Fin M} {b : Bool}
    {V U : Type} [AddCommGroup V] [Module (Coeff.O p t) V]
    [AddCommGroup U] [Module (Coeff.O p t) U]
    {ρ : GK k →* Module.End (Coeff.O p t) V}
    {x : Finset (Fin l) → GK k → V} {c : V}
    {j : Fin l} {J : Finset (Fin l)} {C : Cut F u v b ρ x c j J}
    {inc : U →ₗ[Coeff.O p t] V}
    {ρ' : GK k →* Module.End (Coeff.O p t) U}
    {Z : QACorner.Facets (Coeff.pi p t) j J (GK k) U}
    (R : C.Realizes inc ρ' h Z)
    {A : AbVar k} {f : V →ₗ[Coeff.O p t] Trace A p t} (H : C.OnTrace f)
    {N : Type} [AddCommGroup N] {E : AddMonoid.End N}
    {β : DiscreteAction (GK k) N}
    {s : Scale (Primary.operator p (Change.D A p t k)) E e}
    {r : QACorner.Readings (Coeff.pi p t) U E}
    (full : r.Complete) (sep : r.Separates)
local notation "π" => Coeff.pi p t
local notation "D" => insert j J
local notation "η" => atVertex F u v b D
local notation "lc" => QACorner.Grid.lc F u v b D
local notation "q" => QACorner.Grid.trace A p t
local notation "ram" => ramified p t (pointAction A k) η lc
local notation "pr" => QACorner.Readings.project q r ram s full sep
namespace Realizes
include R

theorem throughTrace : H.onFull.Realizes (f.comp inc) ρ' h Z :=
  C.push_realizes f _ _ _ R

theorem projected_integral
    (ret : ∀ y, pr (f (inc y)) = π^e • y) :
    H.interpolant.panel.Integral s r full sep (e+h) :=
  (R.throughTrace H).native_integral pr ret

theorem adjustment (carry : Carries s (Primary.action p (Change.model A η lc)) β)
    (ret : ∀ y, pr (f (inc y)) = π^e • y) :
    QACorner.Grid.Adjustment H.interpolant β s r (e+h) :=
  ⟨carry,full,sep,R.projected_integral H full sep ret⟩

theorem adjusted (adj : QACorner.Grid.Adjustment H.interpolant β s r (e+h))
    (stable : ∀ g y, inc (ρ' g y) = ρ g (inc y))
    (ret : ∀ y, pr (f (inc y)) = π^e • y) :
    adj.division.facets = Z :=
  (R.throughTrace H).native_division pr ret adj.division fun g y =>
    (congrArg f (stable g y)).trans (H.equivariant g (inc y))

end Realizes
end QAInterp.Cut
#print axioms QAInterp.Cut.Realizes.throughTrace
#print axioms QAInterp.Cut.Realizes.projected_integral
#print axioms QAInterp.Cut.Realizes.adjustment
#print axioms QAInterp.Cut.Realizes.adjusted
