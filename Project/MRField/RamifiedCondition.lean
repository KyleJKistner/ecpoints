import MRField.InertiaBound
import MRField.LocalCount

/-!
# The residual local condition at a ramified place
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace MRField.Isogeny.Kernel
open MRField Orbit
open scoped Classical
variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
    {ρ : DiscreteAction G M} {p a l : ℕ} [hp : Fact p.Prime]
    {φ : G →* Indices p a} {hc : IsLocallyConstant φ}
    (N : Isogeny.Kernel (twist (LastStep p a) ρ φ hc) (delta p a M) l)
variable {I : Subgroup G} {U : Set G} (H : N.Subspace)
  (good : InertiaGood ρ I p) (hr : ¬ I ≤ φ.ker) (hu : (I : Set G) ⊆ U)

theorem lift_killed {n : ℕ} {x : N.Space} (h : x ∈ level N.parameter n) :
    (p^(l+n)) • x = 0 := by
  obtain ⟨y,hy,rfl⟩ := N.lift_level le_rfl h
  rw [← map_nsmul,(ramified p a ρ φ hc).killed ((level.mem _ _).mp hy),map_zero]

include good hr hu

theorem enough : N.Enough U (Coeff.e p a) := by
  intro x hx h
  exact N.invariant_level good hr (N.lift_killed hx) (fun g hg => h g (hu hg))

theorem ramified_size :
    counts N (Coeff.e p a) U * Nat.card (N.condition H U (Coeff.e p a)) =
      Nat.card H.H * counts (N.extend H) (Coeff.e p a) U :=
  N.condition_size _ _ (N.enough good hr hu)

theorem condition_iff (z : U → N.Space) :
    z ∈ N.condition H U (Coeff.e p a) ↔
      (∀ t, z t ∈ H.H) ∧ ∃ (n : ℕ) (x : N.Space), (p^n) • x = 0 ∧ N.coboundary U x = z := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨h,hx⟩ := (N.lifts_iff H U x).mp hx
    have hy : x ∈ level N.parameter (Coeff.e p a+1) := by
      rw [level.mem,pow_succ' N.parameter (Coeff.e p a),end_mul]
      exact H.killed hx
    exact ⟨fun t => h t.val t.prop,_,x,N.lift_killed hy,rfl⟩
  rintro ⟨h,n,x,hx,rfl⟩
  refine ⟨x,(N.lifts_iff H U _).mpr ⟨fun g hg => h ⟨g,hg⟩,?_⟩,rfl⟩
  apply (N.project_iff H x).mp
  apply (N.extend H).invariant_level good hr (n := n)
  · rw [← map_nsmul,hx,map_zero]
  intro g hg
  rw [project_action,← sub_eq_zero,← map_sub]
  change N.action.boundary x g ∈ (N.project H).ker
  rw [project_ker]
  exact h ⟨g,hu hg⟩

end MRField.Isogeny.Kernel
#print axioms MRField.Isogeny.Kernel.ramified_size
#print axioms MRField.Isogeny.Kernel.condition_iff
