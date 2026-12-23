import MRField.Release.QACornerComponent
import MRField.Release.QACornerDivide

/-! Combining the coefficient projection with division at a local
site. The source and local characters may differ. Their ramification
certificates give the same restriction to the primary group. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace QACorner.Facets.Division
open MRField MRScout.Lattice Finset MRChecks.Interpolation
variable {p t e e' l : ℕ} [Fact p.Prime] {ι U V M N G H : Type}
  [DecidableEq ι] [AddCommGroup U] [AddCommGroup V]
  [Module (Coeff.O p t) U] [Module (Coeff.O p t) V]
  [AddCommGroup M] [AddCommGroup N] [Group G] [TopologicalSpace G]
  {D : AddMonoid.End M} {E : AddMonoid.End N}
  {α ρ : DiscreteAction G M}
  {z : ι} {J : Finset ι} {F : Facets (Coeff.pi p t) z J G U}
  (q : Readings (Coeff.pi p t) U D) (r : Readings (Coeff.pi p t) V E)
  (ram : Ramified α D p e) (loc : Ramified ρ D p e')
  (s : Scale (Primary.operator p D) E l)
  (complete : r.Complete) (sep : r.Separates)
  {h : ℕ} (d : Division F (q.project r ram s complete sep) h)
  (τ : H → G) (cond : LocalRule D H)
local notation "π" => Coeff.pi p t

theorem transfer {I : Finset ι} (hi : I ⊂ insert z J)
    (hx : (fun g => eval π (F.raw g) I) ∘ τ ∈ q.condition cond) :
    eval π (d.facets.atSite τ) I ∈ r.condition ((cond.primary loc).push s.out s.forward) := by
  rw [show cond.primary loc = cond.primary ram from rfl]
  exact d.site τ (r.saturated ((cond.primary ram).push s.out s.forward)) hi
    (q.project_test r ram s complete sep cond (x := (fun g => eval π (F.raw g) I) ∘ τ) hx)

end QACorner.Facets.Division
#print axioms QACorner.Facets.Division.transfer
