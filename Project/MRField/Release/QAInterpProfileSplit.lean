import MRField.Release.QAInterpProfile
import MRField.Release.QAInterpWorkingFirst
import MRField.Release.QAInterpMarkedTable

/-! Residual inertia on a realized proper table, at an unchanged
option or an option of the distinguished direction. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8600
namespace QAInterp
open Finset MRField MRField.Orbit MRScout.Lattice
open OAI.NumberTheory.Transcendence Arith Arith.Local
open MRChecks.Power
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {A : SAV.AbVar k}
    {N : Type} [AddCommGroup N] {E : AddMonoid.End N}
    {p t b : ℕ} [Fact p.Prime] {β : DiscreteAction (SAV.GK k) N}
    {U : Type} [AddCommGroup U] [Module (Coeff.O p t) U]
    {q : QACorner.Readings (Coeff.pi p t) U E}

omit [NumberField k] in
theorem first_kill (q : QACorner.Readings (Coeff.pi p t) U E) (x : level E 1) :
    p • x = 0 := by
  obtain ⟨u,e⟩ := q.onto 1 x.val x.property
  apply Subtype.ext
  change p • x.val = 0
  rw [← e]
  exact read_killed q u

variable {ι : Type} [DecidableEq ι] {z : ι} {J : Finset ι}
    {F : QACorner.Facets (Coeff.pi p t) z J (SAV.GK k) U}
    {η : Finset ι → SAV.GK k →* Indices p t}
    {hc : IsLocallyConstant (η (insert z J))} {ht : IsLocallyConstant (η ∅)}
    {s : Scale (Primary.operator p (Change.D A p t k)) E b}
    (prof : QACorner.Profile A η hc ht F s q)
    (act : Carries s (Primary.action p (Change.model A (η (insert z J)) hc)) β)
    (st : β.stable E)
local notation "top" => η (insert z J)

include prof act

theorem split_constant (i : QACorner.Point) (ok : QACorner.Good.sound A p i.1)
    (many : J.Nonempty) (fixed : QACorner.ConstantAt z J η i) :
    QACorner.Projection.Split i.2 F st :=
  QACorner.Kummer.outside_split A top hc (r := i.1) i.2 s act (C := F)
    ok (fun g _ => (prof.fixed i many fixed).2.1 g)

theorem split_varying (i : QACorner.Point) (ok : QACorner.Good.sound A p i.1)
    (vary : QACorner.VariesAt z J η i z) :
    QACorner.Projection.Split i.2 F st :=
  QACorner.Kummer.outside_split A top hc (r := i.1) i.2 s act (C := F)
    ok (fun g _ j hj => (prof.varying _ z (mem_insert_self _ _) vary).2 g j
      (mem_insert_of_mem hj) (fun e => F.out (e ▸ hj)))

theorem removable_constant (X : QACorner.Projection F st)
    {D : Marks k} {w : Site k}
    (ok : QACorner.Good.sound A p w.resPrime) (many : J.Nonempty)
    (fixed : QACorner.ConstantAt z J η (D.point w))
    (usual : QACorner.ConstantAt z J η (QACorner.standard w))
    (read : ReadsP p D w)
    (mark : ∀ I ⊆ J, F.raw (D.τ w) I ∈ multiples (Coeff.pi p t) 1 U) :
    X.Removable (pointAt w) :=
  table_removable X (first_kill q) read prof.continuous
    (split_constant prof act st (D.point w) ok many fixed) mark
    (split_constant prof act st (QACorner.standard w) ok many usual)

end QAInterp
#print axioms QAInterp.first_kill
#print axioms QAInterp.split_constant
#print axioms QAInterp.split_varying
#print axioms QAInterp.removable_constant
