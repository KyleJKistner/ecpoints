import MRField.FaceDigits
import MRField.OrbitPrecision

/-! # A recorded singleton gives both lower bounds without completing the coefficient ring -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1070000
namespace MRField.FinitePair
open MRChecks MRChecks.Power MRChecks.Scored Submodule
variable {k l p colors : ℕ} [Fact p.Prime] {L R M N G : Type}
    [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    {π : R}
variable [Group G]

theorem span_single {u : ℕ} (ρ : G → Module.End R M) (orbit : Initial.enough π l u ρ)
    (α : G → R) (unit : ∀ g, IsUnit (α g))
    (f : G → M) (eq : ∀ g h, f (g*h) = f g + α g • ρ g (f h))
    (prim : ∃ g, f g ∉ multiples π u M)
    (s : Set M) (seen : ∀ g, f g ∈ s) (tail : ∀ x ∈ multiples π (l+1) M, f 1 + x ∈ s) :
    multiples π l M ≤ span R s := by
  obtain ⟨a,nz⟩ := prim
  apply (orbit (f a) nz).trans
  refine sup_le (span_le.mpr ?_) ?_
  · rintro _ ⟨g,rfl⟩
    apply Stable.cancel _ (unit g)
    have sub := (span R s).sub_mem (subset_span (seen (g*a))) (subset_span (seen g))
    rwa [eq,add_sub_cancel_left] at sub
  intro z hz
  simpa only [add_sub_cancel_left] using
    (span R s).sub_mem (subset_span (tail z hz)) (subset_span (seen 1))

theorem first_seen {u : ℕ} (ρ : G → Module.End R M) (orbit : Initial.enough π l u ρ)
    (α : G → R) (unit : ∀ g, IsUnit (α g))
    (x : G → M) (y : G → N)
    (eq : ∀ g h, x (g*h) = x g + α g • ρ g (x h))
    (prim : ∃ g, x g ∉ multiples π u M) :
    multiples π l M ≤ span R (Prod.fst '' decode (encode π l x y)) := by
  refine span_single ρ orbit α unit x eq prim _
    (fun g => ⟨_,present π l x y g,rfl⟩) ?_
  intro z hz
  refine ⟨(x 1 + z,y 1),⟨1,Prod.ext ?_ rfl⟩,rfl⟩
  apply (Submodule.Quotient.eq _).mpr
  simpa using (multiples π (l+1) M).neg_mem hz

theorem second_seen {u : ℕ} (ρ : G → Module.End R N) (orbit : Initial.enough π l u ρ)
    (α : G → R) (unit : ∀ g, IsUnit (α g))
    (x : G → M) (y : G → N)
    (eq : ∀ g h, y (g*h) = y g + α g • ρ g (y h))
    (prim : ∃ g, y g ∉ multiples π u N) :
    multiples π l N ≤ span R (Prod.snd '' decode (encode π l x y)) := by
  refine span_single ρ orbit α unit y eq prim _
    (fun g => ⟨_,present π l x y g,rfl⟩) ?_
  intro z hz
  refine ⟨(x 1,y 1 + z),⟨1,Prod.ext rfl ?_⟩,rfl⟩
  apply (Submodule.Quotient.eq _).mpr
  simpa using (multiples π (l+1) N).neg_mem hz

end MRField.FinitePair
#print axioms MRField.FinitePair.first_seen
#print axioms MRField.FinitePair.second_seen
