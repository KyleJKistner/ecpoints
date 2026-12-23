import MRField.Release.ScoutBlockLabel
import MRField.GraphCut

/-!
# The host boundary cut contains every neutral coboundary

Membership uses only stability and the first-level condition.
No compatibility is needed between label values.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6300
namespace MRScout.Residual.Transport
open MRField Isogeny Orbit
open scoped Classical
variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
    {ρ : DiscreteAction G M} {p a l : ℕ} [hp : Fact p.Prime]
    (N : Family ρ p a l)

local notation "γ" => (generator (p^(a+1)))⁻¹

open MRField.Ambient
variable (H : (specialize N 1 (one_lc _ _ _)).Subspace) (U : Set G) (θ : G → Indices p a)

theorem all_boundaries (t : N.Space) (ht : t ∈ H.H) :
    (fun g : U => (specialize N 1 (one_lc _ _ _)).action.boundary t g.val)
      ∈ boundaryCut N H U θ := by
  have hm : t ∈ level N.parameter 1 := by
    rw [level.one]
    exact H.killed ht
  refine ⟨⟨t,level.mono N.parameter (Nat.succ_le_succ (Nat.zero_le _)) hm,?_⟩,?_⟩
  · funext g
    change N.action.act (g.val,θ g.val) t - t = N.action.act (g.val,1) t - t
    rw [any_label N _ _ (H.killed ht)]
  · intro g
    exact H.H.sub_mem (H.stable g.val ht) ht

end MRScout.Residual.Transport
#print axioms MRScout.Residual.Transport.all_boundaries
