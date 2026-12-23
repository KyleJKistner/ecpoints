import MRField.Release.ScoutBlockGenerator
import MRField.GraphCut

/-!
# A split second level makes the actual cut onto on inertia

The only hypotheses on the label are a single prescribed value at
the chosen element and that it be defined on the group. The action
need only fix the second level over the observed subgroup.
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

def split_second : Prop :=
  ∀ g ∈ U, ∀ x ∈ level N.parameter 2, N.action.act (g,1) x = x

theorem onto_cut (sur : Function.Surjective N.parameter) (fixed : split_second N U)
    (i : U) (label : θ i.val = γ) (t : N.Space) (ht : t ∈ H.H) :
    ∃ f ∈ boundaryCut N H U θ, f i = t := by
  obtain ⟨x,hx⟩ := sur t
  have hk : N.parameter t = 0 := H.killed ht
  have lev : x ∈ level N.parameter 2 := by
    rw [level.mem,sq,end_mul,hx,hk]
  have more : x ∈ level N.parameter (Coeff.e p a + 1) :=
    level.mono _ (Nat.succ_le_succ (Coeff.e_pos p a)) lev
  have act (g : U) : graph N U θ x g =
      N.action.act (1,θ g.val) x - x := by
    change N.action.act (g.val,θ g.val) x - x = _
    have eq : (g.val,θ g.val) = ((1,θ g.val) : G × Indices p a) * (g.val,1) := by simp
    rw [eq,map_mul,end_mul,fixed _ g.property x lev]
  refine ⟨graph N U θ x,⟨⟨x,more,rfl⟩,?_⟩,?_⟩
  · intro g
    obtain ⟨m,e⟩ := phase_multiple N hx hk (θ g.val)
    rw [act,e,add_sub_cancel_right]
    exact H.H.nsmul_mem ht _
  · rw [act,label,generator_adds,hx,add_sub_cancel_right]

end MRScout.Residual.Transport
#print axioms MRScout.Residual.Transport.split_second
#print axioms MRScout.Residual.Transport.onto_cut
