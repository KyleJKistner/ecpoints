import MRField.Level

/-!
# Integral cochains and crossed homomorphisms with discrete coefficients
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open SAV
open scoped Classical

namespace DiscreteAction
variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M] (ρ : DiscreteAction G M)

/-- All continuous one-cocycles. -/
def cycles : AddSubgroup (G → M) where
  carrier := ρ.crossed
  zero_mem' := ⟨.zero,by simp⟩
  add_mem' {x y} h k := ⟨h.1.add k.1,fun g t => by
    simp only [Pi.add_apply,h.2,k.2,map_add]; abel⟩
  neg_mem' {x} h := ⟨h.1.neg,fun g t => by
    simp only [Pi.neg_apply,h.2,map_neg]; abel⟩

def boundaries : AddSubgroup (G → M) where
  carrier := Set.range ρ.boundary
  zero_mem' := ⟨0,funext fun g => by simp [boundary]⟩
  add_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨x+y,funext fun g => by rw [Pi.add_apply,boundary,boundary,boundary,map_add]; abel⟩
  neg_mem' := by
    rintro _ ⟨x,rfl⟩
    exact ⟨-x,funext fun g => by rw [Pi.neg_apply,boundary,boundary,map_neg]; abel⟩

theorem d_le : ρ.boundaries ≤ ρ.cycles := by
  rintro _ ⟨x,rfl⟩
  exact ρ.boundary_crossed x

theorem mapped {T : AddMonoid.End M} (hT : ρ.stable T) {z : G → M} (hz : z ∈ ρ.cycles) :
    (fun g => T (z g)) ∈ ρ.cycles := by
  refine ⟨hz.1.comp T,fun g t => ?_⟩
  simp only [hz.2,map_add]
  exact congrArg (T (z g) + ·) (DFunLike.congr_fun (hT g).symm.eq (z t))

end DiscreteAction

def pointwise {G M : Type} [AddCommGroup M] (D : AddMonoid.End M) :
    AddMonoid.End (G → M) where
  toFun z g := D (z g)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

theorem pointwise_power {G M : Type} [AddCommGroup M] (D : AddMonoid.End M)
    (n : ℕ) (z : G → M) (g : G) : (pointwise D ^ n) z g = (D ^ n) (z g) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ n ih => rw [pow_succ',pow_succ',end_mul,end_mul]; exact congrArg D ih

end MRField
#print axioms MRField.DiscreteAction.mapped
