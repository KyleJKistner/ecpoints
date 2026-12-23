import MRField.AllBoundaries
import MRField.BlockSelection

/-! # Transport a full evaluation at a conjugate to the marked decomposition group -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace MRField.Ambient
open SAV Isogeny Orbit Change
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
  {p a l : ℕ} [hp : Fact p.Prime]
  (N : Candidates A p a l)
open Detection
variable (H : Block N) (θ : Labels k p a) (s : Finset Marked)
    {D₀ : Type} [Group D₀] {π : GK k →* D₀}
    (hπ : TrivialOn N π)
attribute [local instance] finite_space

theorem twisted_evaluation {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
    (ρ : DiscreteAction G M) {z : G → M} (hz : z ∈ ρ.cycles) (σ g : G) :
    (z + ρ.boundary (z σ⁻¹)) g = ρ.act σ⁻¹ (z (σ*g*σ⁻¹)) := by
  have he : z (1 : G) = 0 := by
    have h := hz.2 1 1
    rw [one_mul,map_one] at h
    exact add_left_cancel (show z 1 + z 1 = z 1 + 0 from h.symm.trans (add_zero _).symm)
  have h := hz.2 σ⁻¹ σ
  rw [inv_mul_cancel,he] at h
  rw [Pi.add_apply,DiscreteAction.boundary,mul_assoc,hz.2 σ (g*σ⁻¹),
    hz.2 g σ⁻¹,map_add,← end_mul,← map_mul,inv_mul_cancel,map_one,AddMonoid.End.one_apply,
    show ρ.act σ⁻¹ (z σ) = -z σ⁻¹ from eq_neg_of_add_eq_zero_left (by
      rw [add_comm];exact h.symm)]
  abel

theorem observed_conjugate (v : Marked) (g σ : GK k) (hg : g ∈ groupAt k v)
    (hs : Function.Surjective ((primal N H θ s hπ).x (σ*g*σ⁻¹))) :
    Nat.card H.H ≤ Nat.card (seen k v (space N H θ s)) := by
  apply observed N H θ s hπ v g hg
  intro x
  let y : H.H := ⟨(neutral N).action.act σ x.val,H.stable σ x.prop⟩
  obtain ⟨z,hz⟩ := hs y
  let w : space N H θ s := z
  have he : w.val (σ*g*σ⁻¹) = (neutral N).action.act σ x.val := congrArg H.H.subtype hz
  refine ⟨⟨_,(space N H θ s).add_mem w.prop
    (all_boundaries N H θ s (w.prop.2.1 σ⁻¹))⟩,Subtype.ext ?_⟩
  exact (twisted_evaluation (neutral N).action w.prop.1 σ g).trans (by
    rw [he,← end_mul,← map_mul,inv_mul_cancel,map_one];rfl)

end MRField.Ambient
#print axioms MRField.Ambient.observed_conjugate
