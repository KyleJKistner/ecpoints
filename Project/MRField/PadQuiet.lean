import MRField.PadWitness

/-!
# Vanishing on individual inertia elements in the character kernel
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
include hz tors ok away

theorem inertia_zero (g : SAV.GK K) (hg : g ∈ atInertia i e) (ht : φ g = 1) :
    z g = 0 := by
  let T := (alignment i e).some
  obtain ⟨w,hw,he⟩ := killed_witness T N hz tors
  obtain ⟨g,hg,rfl⟩ := hg
  have hf : (T.twistedAt A φ).act g w = w :=
    inertia_trivial (T.local_good A ok away) hw hg ht
  apply N.send_injective T.lift
  rw [← he,DiscreteAction.boundary,hf,sub_self,map_zero,map_zero]

end MRField.Ambient
#print axioms MRField.Ambient.inertia_zero
