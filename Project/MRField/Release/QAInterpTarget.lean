import MRField.Release.QAInterpNativeAdjustment
import MRField.Release.QAInterpComponentLocal
import MRField.FullTarget

/-! The quotient readings of the opposite lattice in MRField.FullTarget.
The projection and its exact scale can be read on the actual quotient
without identifying it with an auxiliary lattice index. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8800
namespace QAInterp
attribute [local instance 5000] pieceAdd pieceModule
open MRField Orbit SAV MRScout.Lattice MRChecks.Power Finset
open MRField.FinitePair.Transfer
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
    {p t d : ℕ} [hp : Fact p.Prime] (P : QADuality.Piece A p t)
    {N : Type} [AddCommGroup N] {E : AddMonoid.End N}
    (f : Scale P.proj.operator E d)
    (back : ∀ x, f.back (f.out x) = (P.proj.operator^d) x)
    (φ : GK k →* Indices p t) (hc : IsLocallyConstant φ)
    {β : DiscreteAction (GK k) N}
local notation "π" => Coeff.pi p t
local notation "q" => QACorner.Grid.trace A p t
local notation "r" => componentReadings P
local notation "V" => lattice r f
local notation "read" => readings r f back (QADuality.Piece.surjective P)
local notation "ram" => ramified p t (pointAction A k) φ hc
local notation "s" => Scale.comp (MRScout.Lattice.Projector.scale (QADuality.Piece.proj P)) f

theorem component_separates : (r).Separates := by
  intro x y he
  apply Subtype.ext
  apply Subtype.ext
  funext n
  exact congrArg (fun z : P.proj.e.range => z.val.val) (he n)

namespace Target

theorem full : (read).Complete :=
  complete r f back P.surjective (component_complete P)

theorem sep : (read).Separates :=
  separates r f back P.surjective (component_separates P)

private theorem carry_of_out {G M N : Type} [Group G] [TopologicalSpace G]
    [AddCommGroup M] [AddCommGroup N] {D : AddMonoid.End M} {E : AddMonoid.End N}
    {a : ℕ} (f : Scale D E a) {α : DiscreteAction G M} {β : DiscreteAction G N}
    (stable : α.stable D) (ret : ∀ x, f.back (f.out x) = (D^a) x)
    (act : ∀ g x, f.out (α.act g x) = β.act g (f.out x)) : Carries f α β where
  out := act
  back g y := by
    obtain ⟨x,rfl⟩ := f.onto y
    rw [← act,ret,ret]
    exact DFunLike.congr_fun ((stable g).pow_right a).eq.symm x

omit [NumberField k] in
include back in
theorem carries (act : ∀ g x, f.out ((P.action φ hc).act g x) = β.act g (f.out x)) :
    Carries s (Primary.action p (Change.model A φ hc)) β :=
  (P.carries φ hc).comp (carry_of_out f (P.stable φ hc) back act)

local notation "pr" => QACorner.Readings.project q read ram s (full P f back) (sep P f back)

theorem projection (y : Trace A p t) :
    pr y = move r f (P.project y) := by
  apply sep P f back
  intro n
  exact ((q).project_at read ram s (full P f back) (sep P f back) y n).trans
    (at_move r f n (P.project y)).symm

theorem on_target (x : V) :
    pr (P.lattice.subtype x.val) = π^(P.l+d) • x := by
  rw [projection]
  apply Subtype.ext
  change (move r f (P.project x.val.val)).val = π^(P.l+d) • x.val
  rw [P.project_on,move_val,smul_comm,pow_add π,mul_smul]

end Target
end QAInterp
#print axioms QAInterp.component_separates
#print axioms QAInterp.Target.full
#print axioms QAInterp.Target.sep
#print axioms QAInterp.Target.carries
#print axioms QAInterp.Target.projection
#print axioms QAInterp.Target.on_target
