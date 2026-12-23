import MRField.PadGood
import MRField.PadAlignment
import MRField.BaseChange

/-!
# Pulling back the local trace twist along ambient automorphisms
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 860000
namespace MRField.Ambient
open SAV SAV.Descent OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.RankCircuits
open scoped Classical
variable {k K : Type} [Field k] [NumberField k] [Algebra k ℂ]
  [Field K] [NumberField K] [Algebra k K]
  {i : AlgebraicClosure K →ₐ[k] ℂ} {r : Nat.Primes} {e : Pad r}
  (A : AbVar k) (B : Alignment i e) {p a l : ℕ} [hp : Fact p.Prime]
  {φ : GK K →* Orbit.Indices p a} {hc : IsLocallyConstant φ}

scoped instance discTopo (F : Amb) (e : Pad r) : TopologicalSpace (decomposition F e) := ⊥
scoped instance disc (F : Amb) (e : Pad r) : DiscreteTopology (decomposition F e) := ⟨rfl⟩

namespace Alignment
open Orbit

def onPoints : DiscreteAction (decomposition (ground i) e)
    (A.Point (AlgebraicClosure B.v.Completion)) where
  act := (pointAction A _).act.comp B.here
  lc _ _ := isOpen_discrete _

theorem local_good (ok : (action A i).InertiaGood r) (away : ¬ r.val ∣ p) :
    InertiaGood (B.onPoints A) (inertiaGroup (ground i) e) p := by
  intro g hg x n h
  exact transfer i e A ok away B.j B.closure_le (overBase e _ g) (B.attach g) rfl hg x n h

theorem lc (φ : GK K →* Indices p a) :
    IsLocallyConstant (φ.comp (restriction i e)) := fun _ => isOpen_discrete _

abbrev twistedAt (φ : GK K →* Indices p a) :=
  twist (LastStep p a) (B.onPoints A) (φ.comp (restriction i e)) (lc (i := i) (e := e) φ)

theorem at_eq (φ : GK K →* Indices p a) (hc : IsLocallyConstant φ)
    (g : decomposition (ground i) e) (x : Change.fibre A p a B.v.Completion) :
    (B.twistedAt A φ).act g x =
      (Change.model A (φ.comp B.lift.res) (Change.local_char B.lift φ hc)).act (B.here g) x := by
  apply Subtype.ext
  funext j
  rw [Change.model,twistedAt,twist_apply,twist_apply,MonoidHom.comp_apply,MonoidHom.comp_apply,
    B.restrict]
  rfl

end Alignment
end MRField.Ambient
#print axioms MRField.Ambient.Alignment.local_good
#print axioms MRField.Ambient.Alignment.at_eq
