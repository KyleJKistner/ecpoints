import MRField.Release.QACornerPlaces
import MRField.Release.QAInterpPanelRotation
import MRField.Release.QAInterpStationary
import MRField.Release.QACornerCalm

/-! The actual local maps at marked prolongations. In particular the
same group element can test both chosen cochains at a moving prime. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 7400
namespace QAInterp
open MRField MRField.Orbit MRChecks.Power MRChecks.Interpolation
open OAI.NumberTheory.Transcendence Arith Arith.Local
open scoped Classical
variable {k : Type} [Field k] [NumberField k]
    {ℓ : ℕ} [hp : Fact ℓ.Prime] (e : qbar →+* Qpbar ℓ)
local notation "K₀" => Arch.number k

def inertiaSet (k : Type) [Field k] [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime]
    (e : qbar →+* Qpbar ℓ) : Set (localGal (Arch.number k) e) :=
  {a | a.val ∈ Arith.Local.inertia ℓ}

theorem in_inertia (a : localGal K₀ e) (ha : a ∈ inertiaSet k e) :
    QACorner.localMap (k := k) e a ∈ Ambient.inertiaRegion (r := ⟨ℓ,hp.out⟩) e k :=
  ⟨resK K₀ e a,⟨a,ha,rfl⟩,rfl⟩

theorem vanish_inertial {p t : ℕ} [Fact p.Prime]
    {U : Type} [AddCommGroup U] [Module (Coeff.O p t) U] :
    QACorner.Projection.Inertial e (vanish (Coeff.O p t) U (inertiaSet k e)) :=
  fun _ h => h

namespace Marks
variable (D : Marks k) (w : Site k)

abbrev point : QACorner.Point := ⟨w.resPrime,D.emb w⟩

theorem place : QACorner.Point.place k (D.point w) = w := D.above w

abbrev restrict : localGal (Arch.number k) (D.emb w) →* SAV.GK k :=
  QACorner.localMap (k := k) (D.emb w)

theorem in_dec (g : localGal K₀ (D.emb w)) : D.restrict w g ∈ dec D w := by
  change Arch.group k ((Arch.group k).symm (resK K₀ (D.emb w) g)) ∈ decompAt K₀ (D.emb w)
  rw [MulEquiv.apply_symm_apply]
  exact ⟨g,rfl⟩

theorem chosen_lift : ∃ a ∈ inertiaSet k (D.emb w), D.restrict w a = D.τ w := by
  obtain ⟨a,ha,he⟩ := D.inside w
  exact ⟨a,ha,(congrArg (Arch.group k).symm he).trans (MulEquiv.symm_apply_apply _ _)⟩

def marked := (D.chosen_lift w).choose

theorem inertial : D.marked w ∈ inertiaSet k (D.emb w) :=
  (D.chosen_lift w).choose_spec.1

theorem value : D.restrict w (D.marked w) = D.τ w :=
  (D.chosen_lift w).choose_spec.2

end Marks
end QAInterp
#print axioms QAInterp.in_inertia
#print axioms QAInterp.vanish_inertial
#print axioms QAInterp.Marks.place
#print axioms QAInterp.Marks.in_dec
#print axioms QAInterp.Marks.chosen_lift
#print axioms QAInterp.Marks.inertial
#print axioms QAInterp.Marks.value
