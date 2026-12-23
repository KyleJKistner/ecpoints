import MRField.Release.QAInterpMixedSpace
import MRField.Release.QAInterpMixedRule
import MRField.Release.QAInterpUnramified

/-! Working conditions on the support, inertia alone off it.
The Selmer parameter still uses the same projected Kummer rules. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 8400
namespace QAInterp.Mixed
open MRField Orbit SAV MRScout.Lattice
open OAI.NumberTheory.Transcendence Arith Arith.Local
open scoped Classical
variable {k : Type} [Field k] [NumberField k] (A : AbVar k)
    {p t b : ℕ} [hp : Fact p.Prime]
    (φ : SAV.GK k →* Indices p t) (hc : IsLocallyConstant φ)
    {N : Type} [AddCommGroup N] {E : AddMonoid.End N}
    {β : DiscreteAction (SAV.GK k) N}
    (s : Scale (Primary.operator p (Change.D A p t k)) E b)
    (act : Carries s (Primary.action p (Change.model A φ hc)) β)
    {U : Type} [AddCommGroup U] [Module (Coeff.O p t) U]
    (q : QACorner.Readings (Coeff.pi p t) U E) (S : Set (Site k))
local notation "M" => QACorner.Point.map k
local notation "pl" => QACorner.Point.place k

def Clean : Prop := ∀ w ∉ S, w ∉ exceptions A p ∧ QACorner.Good.sound A p w.resPrime ∧
    ∀ g : localGal (Arch.number k) (pointAt w), g.val ∈ Arith.Local.inertia w.resPrime.val →
      φ (QACorner.localMap (k := k) (pointAt w) g) = 1

def tests : QACorner.Point.Conditions k (Coeff.O p t) U := fun i =>
  if pl i ∈ S then QACorner.Kummer.working A φ hc s q i
  else vanish (Coeff.O p t) U (inertiaSet k i.2)

theorem inside (i : QACorner.Point) (hi : pl i ∈ S) :
    tests A φ hc s q S i = QACorner.Kummer.working A φ hc s q i := ite_eq_left hi

theorem outside (i : QACorner.Point) (hi : pl i ∉ S) :
    tests A φ hc s q S i = vanish (Coeff.O p t) U (inertiaSet k i.2) := ite_eq_right hi

variable (o e : QACorner.Point)
    (ho : QACorner.Point.place k o ∈ S) (he : QACorner.Point.place k e ∈ S) (clean : Clean A φ S)
    (sep : q.Separates)
local notation "points" => QACorner.Point.places k o e
local notation "P" => tests A φ hc s q S

include act ho he clean sep in
theorem valid (n : ℕ) :
    Valid (H := fun i : ↥points => QACorner.Point.group k i.val) (fun i : ↥points => (M i.val : QACorner.Point.group k i.val → SAV.GK k))
      (fun i => QACorner.Kummer.projected A φ hc s i.val) q (fun i => P i.val) β n := by
  constructor
  · intro i
    obtain ⟨i,hi⟩ := i
    change QACorner.Kummer.working A φ hc s q i ≤ P i
    by_cases hs : pl i ∈ S
    · exact le_of_eq (inside A φ hc s q S i hs).symm
    rw [outside A φ hc s q S i hs]
    rcases hi with rfl | rfl | ⟨w,_,_,rfl⟩
    · exact (hs ho).elim
    · exact (hs he).elim
    rw [QACorner.Point.standard_place] at hs
    obtain ⟨_,good,triv⟩ := clean w hs
    exact QACorner.Kummer.inertial A φ hc (r := w.resPrime) (pointAt w) s q sep good triv
  · intro i z hz _ u hu eq
    obtain ⟨i,hi⟩ := i
    change u ∈ P i at hu
    change z ∘ (M i) ∈ (QACorner.Kummer.projected A φ hc s i).test
    by_cases hs : pl i ∈ S
    · rw [inside A φ hc s q S i hs] at hu
      rw [show z ∘ (M i) = q.value n ∘ u from funext eq]
      exact hu n
    rw [outside A φ hc s q S i hs] at hu
    rcases hi with rfl | rfl | ⟨w,_,_,rfl⟩
    · exact (hs ho).elim
    · exact (hs he).elim
    rw [QACorner.Point.standard_place] at hs
    obtain ⟨ok,_,triv⟩ := clean w hs
    exact unramified A φ hc s act w ok triv hz
      (fun g hg => (eq g).trans ((congrArg (q.value n) (hu g hg)).trans (map_zero _)))

end QAInterp.Mixed
#print axioms QAInterp.Mixed.inside
#print axioms QAInterp.Mixed.outside
#print axioms QAInterp.Mixed.valid
