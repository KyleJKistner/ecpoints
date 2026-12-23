import MRField.PadCondition
import MRField.PadQuiet
import MRField.PadComparison

/-!
# The actual quotient cocycles at every marked place away from a fixed set
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 905000
namespace MRField.Ambient
open SAV Change Orbit Isogeny
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith.Local
open OAI.NumberTheory.RankCircuits
open scoped Classical
attribute [local instance] baseAlgebra
variable {k : Type} [Field k] [NumberField k] (A : AbVar k)
  (p : ℕ) [hp : Fact p.Prime]

def Good (r : Nat.Primes) := (SAV.Descent.action A (embedding k)).InertiaGood r ∧ ¬ r.val ∣ p

theorem good_primes : ∀ᶠ r in Filter.cofinite, Good A p r := by
  have finite : {r : Nat.Primes | r.val ∣ p}.Finite := by
    apply Set.Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
    exact (Set.finite_Iic p).subset (by
      rintro _ ⟨r,hr,rfl⟩
      exact Nat.le_of_dvd hp.out.pos hr)
  exact (good A (embedding k)).and (show ∀ᶠ r : Nat.Primes in Filter.cofinite, ¬ r.val ∣ p from
    Filter.eventually_cofinite.mpr (by simpa only [not_not] using finite))

variable {A p} {r : Nat.Primes} (ι : qbar →+* Qpbar r.val) (h : Good A p r)
  {a l n : ℕ} {φ : SAV.GK k →* Indices p a} {hc : IsLocallyConstant φ}
  (N : Kernel (Change.model A φ hc) (D A p a k) l)
  {z : SAV.GK k → N.Space} (hz : z ∈ N.admissible) (tors : ∀ g, (p^n) • z g = 0)

include h

theorem on_inertia : InertiaGood (pointAction A k) (inertiaRegion ι k) p := by
  obtain ⟨e,he⟩ := exists_match ι
  intro t ht
  exact global_good (embedding k) e A h.1 h.2 t (inertia_le_at e ι k he ht)

include hz tors in
theorem vanish {g : SAV.GK k} (hg : g ∈ inertiaRegion ι k) (ht : φ g = 1) : z g = 0 := by
  obtain ⟨e,he⟩ := exists_match ι
  exact inertia_zero N hz tors h.1 h.2 g (inertia_le_at e ι k he hg) ht

include hz tors in
theorem marked_condition (hr : ¬ inertiaRegion ι k ≤ φ.ker) (H : N.Subspace)
    (hv : ∀ g, z g ∈ H.H) :
    (fun g : region ι k => z g.val) ∈ N.condition H (region ι k) (Coeff.e p a) := by
  obtain ⟨e,he⟩ := exists_match ι
  have hr' : ¬ atInertia (embedding k) e ≤ φ.ker :=
    fun hu => hr ((inertia_le_at e ι k he).trans hu)
  obtain ⟨x,hx,hh⟩ := loud N hz tors h.1 h.2 hr'
  apply (N.condition_iff H (on_inertia ι h) hr (contained ι k) _).mpr
  exact ⟨fun _ => hv _,_,x,hx,funext fun t => hh _ (region_le e ι k he t.prop)⟩

theorem score_identity (hr : ¬ inertiaRegion ι k ≤ φ.ker) (H : N.Subspace) :
    counts N (Coeff.e p a) (region ι k) * Nat.card (N.condition H (region ι k) (Coeff.e p a)) =
      Nat.card H.H * counts (N.extend H) (Coeff.e p a) (region ι k) :=
  N.ramified_size H (on_inertia ι h) hr (contained ι k)

end MRField.Ambient
#print axioms MRField.Ambient.good_primes
#print axioms MRField.Ambient.marked_condition
#print axioms MRField.Ambient.score_identity
