import MRField.LocalRepresentation
import MRField.TorsionDescent
import MRField.QuotientGlobal
import MRField.InertiaBound

/-!
# Pulling an actual quotient cocycle back to local points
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
  {A : AbVar k} (B : Alignment i e) {p a l : ℕ} [hp : Fact p.Prime]
  {φ : GK K →* Orbit.Indices p a} {hc : IsLocallyConstant φ}
open Change Orbit Isogeny
variable (N : Kernel (Change.model A φ hc) (D A p a K) l)
  {n : ℕ} {z : GK K → N.Space} (hz : z ∈ N.admissible)
  (tors : ∀ g, (p^n) • z g = 0)
  (ok : (action A i).InertiaGood r) (away : ¬ r.val ∣ p)

theorem local_witness (hz : z ∈ N.admissible) :
    ∃ w : fibre A p a B.v.Completion, ∀ g : decomposition (ground i) e,
      (N.here B.lift).q ((B.twistedAt A φ).boundary w g) =
        N.send B.lift (z (restriction i e g)) := by
  obtain ⟨w,hw⟩ := hz.2 K B.adjust B.v
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (N.here B.lift).C w
  refine ⟨x,fun g => ?_⟩
  rw [DiscreteAction.boundary,B.at_eq A φ hc]
  have h : (N.here B.lift).action.boundary ((N.here B.lift).q x) (B.here g) =
      N.send B.lift (z (B.lift.res (B.here g))) := congrFun hw (B.here g)
  rw [B.restrict,Kernel.boundary] at h
  exact h

theorem unlift (x : fibre A p a K) (g : decomposition (ground i) e) :
    (N.here B.lift).q ((B.twistedAt A φ).boundary (embed A p a B.lift x) g) =
      N.send B.lift (N.action.boundary (N.q x) (restriction i e g)) := by
  rw [N.boundary,← B.restrict g]
  change _ = (N.here B.lift).q (embed A p a B.lift _)
  rw [map_boundary,DiscreteAction.boundary,B.at_eq A φ hc]
  rfl

include hz tors in
theorem killed_witness :
    ∃ w : fibre A p a B.v.Completion,
      (∀ g, (p^(l+n)) • ((B.twistedAt A φ).boundary w g) = 0) ∧
      ∀ g, (N.here B.lift).q ((B.twistedAt A φ).boundary w g) =
        N.send B.lift (z (restriction i e g)) := by
  obtain ⟨w,hw⟩ := local_witness B N hz
  refine ⟨w,fun g => ?_,hw⟩
  apply (N.here B.lift).torsion_lift
  rw [hw,← map_nsmul,tors,map_zero]

end MRField.Ambient
#print axioms MRField.Ambient.killed_witness
