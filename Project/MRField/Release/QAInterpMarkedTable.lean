import MRField.Release.QAInterpMarkedDescent
import MRField.Release.QACornerTrim

/-! Removing a further old option from the support of the residual
table using only its normalized marked values and the split action. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8500
namespace QAInterp
open Finset MRField MRScout MRScout.Tower MRScout.Scalar
open OAI.NumberTheory.Transcendence Arith Arith.Local
open MRChecks.Power MRChecks.Cochains
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {M : Type} [AddCommGroup M]
    {E : AddMonoid.End M} {p t : ℕ} [Fact p.Prime]
    {α : DiscreteAction (SAV.GK k) M} {L : α.stable E}
    {ι U : Type} [DecidableEq ι] [AddCommGroup U] [Module (Coeff.O p t) U]
    {z : ι} {J : Finset ι} {F : QACorner.Facets (Coeff.pi p t) z J (SAV.GK k) U}
    (X : QACorner.Projection F L) (kill : ∀ x : level E 1, p • x = 0)
    {D : Marks k} {w : Site k}
    (read : ReadsP p D w) (cont : F.continuous)
    (sp : QACorner.Projection.Split (D.emb w) F L)
    (mark : ∀ I ⊆ J, F.raw (D.τ w) I ∈ multiples (Coeff.pi p t) 1 U)
local notation "π" => Coeff.pi p t

include kill read cont sp mark in
theorem table_unramified {ℓ : ℕ} [Fact ℓ.Prime] (e : qbar →+* Qpbar ℓ)
    (above : finPlace (Arch.number k) e = w) : X.UnramifiedTable e := by
  let := AddCommGroup.zmodModule kill
  let := MRScout.Scalar.action (level.action 1 L)
  let := MRScout.Scalar.action (level.action (1+(#J+1)) L)
  let := X.levels.oldAction
  have zero : X.levels.oldVector (D.τ w) = 0 := by
    apply QACorner.Poly.ext
    intro I hi
    obtain ⟨u,hu⟩ := mark I hi
    rw [X.levels.old_coeff _ hi,hu,pow_one,X.red_pi,map_zero]
  have fix (g) (hg : g ∈ inertiaSet k (D.emb w)) : ∀ v : QACorner.Poly.Coeff J (level E 1),
      D.restrict w g • v = v :=
    X.levels.old_fixed_action (sp g hg).1 (sp g hg).2
  intro g hg I hi
  have h : X.levels.oldVector (QACorner.localMap (k := k) e g) = 0 :=
    read_prolongation read (MRChecks.Expansion.crossed X.levels.box)
      (X.levels.old_continuous cont) fix zero e above g hg
  exact (X.levels.old_coeff _ hi).symm.trans (by rw [h,map_zero])

include kill read cont sp mark in
theorem table_removable (std : QACorner.Projection.Split (pointAt w) F L) :
    X.Removable (pointAt w) :=
  ⟨std,table_unramified X kill read cont sp mark (pointAt w) (finPlace_pointAt _)⟩

end QAInterp
#print axioms QAInterp.table_unramified
#print axioms QAInterp.table_removable
