import Bridge.EulerRank

/-!
# Symmetry of multiplicities for representations of a group of invertible order

We pair equivariant maps in opposite directions by the trace. Averaging
rank-one maps supplies enough tests even over a non-splitting field.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

namespace ECPoints.Local.Multiplicity
open Representation Module Function
variable {k H V W : Type} [Field k] [Group H]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (μ : Representation k H V) (ν : Representation k H W)

def traceForm : IntertwiningMap μ ν →ₗ[k] Module.Dual k (IntertwiningMap ν μ) where
  toFun f :=
    { toFun := fun g => LinearMap.trace k W (f.toLinearMap.comp g.toLinearMap)
      map_add' := fun g h => by
        change LinearMap.trace k W (f.toLinearMap.comp (g.toLinearMap+h.toLinearMap)) = _
        rw [LinearMap.comp_add,map_add]
      map_smul' := fun a g => by
        change LinearMap.trace k W (f.toLinearMap.comp (a • g.toLinearMap)) = _
        rw [LinearMap.comp_smul,map_smul]; rfl }
  map_add' f g := LinearMap.ext fun h => by
    change LinearMap.trace k W ((f.toLinearMap + g.toLinearMap).comp h.toLinearMap) = _
    rw [LinearMap.add_comp,map_add]; rfl
  map_smul' a f := LinearMap.ext fun h => by
    change LinearMap.trace k W ((a • f.toLinearMap).comp h.toLinearMap) = _
    rw [LinearMap.smul_comp,map_smul]; rfl

variable [Fintype H]

def test (v : V) (l : Module.Dual k W) : IntertwiningMap ν μ where
  toLinearMap := ∑ h : H, (l.comp (ν h⁻¹)).smulRight (μ h v)
  isIntertwining' g := by
    refine LinearMap.ext fun w => ?_
    simp only [LinearMap.comp_apply,LinearMap.sum_apply,map_sum,LinearMap.smulRight_apply,map_smul]
    refine Fintype.sum_equiv (Equiv.mulLeft g).symm _ _ fun h => ?_
    have e : (Equiv.mulLeft g).symm h = g⁻¹*h := rfl
    simp only [e,mul_inv_rev,inv_inv,← Module.End.mul_apply,← map_mul,mul_inv_cancel_left]

variable [FiniteDimensional k V] [FiniteDimensional k W]

omit [FiniteDimensional k V] in
theorem evaluate (f : IntertwiningMap μ ν) (v : V) (l : Module.Dual k W) :
    traceForm μ ν f (test μ ν v l) = (Fintype.card H : k) * l (f v) := by
  change LinearMap.trace k W
    (f.toLinearMap.comp (∑ h : H, (l.comp (ν h⁻¹)).smulRight (μ h v))) = _
  have sum (F : H → W →ₗ[k] V) : f.toLinearMap.comp (∑ h : H, F h) =
      ∑ h : H, f.toLinearMap.comp (F h) := by
    ext x
    simp [LinearMap.sum_apply]
  rw [sum,map_sum]
  have e (h : H) : f.toLinearMap.comp ((l.comp (ν h⁻¹)).smulRight (μ h v)) =
      (l.comp (ν h⁻¹)).smulRight (ν h (f v)) := by
    refine LinearMap.ext fun w => ?_
    simp only [LinearMap.comp_apply,LinearMap.smulRight_apply,map_smul]
    rw [← f.isIntertwining μ ν h v]
    rfl
  simp only [e,LinearMap.trace_smulRight,LinearMap.comp_apply,
    ← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply]
  simp

omit [FiniteDimensional k V] in
theorem injective (unit : (Fintype.card H : k) ≠ 0) :
    Injective (traceForm μ ν) := by
  refine (injective_iff_map_eq_zero _).mpr fun f e => IntertwiningMap.ext (LinearMap.ext fun v => ?_)
  refine (Module.forall_dual_apply_eq_zero_iff k (f v)).mp fun l => ?_
  exact (mul_eq_zero.mp ((evaluate μ ν f v l).symm.trans
    (LinearMap.congr_fun e (test μ ν v l)))).resolve_left unit

theorem bound (unit : (Fintype.card H : k) ≠ 0) :
    finrank k (IntertwiningMap μ ν) ≤ finrank k (IntertwiningMap ν μ) := by
  have h := LinearMap.finrank_le_finrank_of_injective (injective μ ν unit)
  rwa [Subspace.dual_finrank_eq] at h

theorem symmetry (unit : (Fintype.card H : k) ≠ 0) :
    finrank k (IntertwiningMap μ ν) = finrank k (IntertwiningMap ν μ) :=
  le_antisymm (bound μ ν unit) (bound ν μ unit)

end ECPoints.Local.Multiplicity
#print axioms ECPoints.Local.Multiplicity.symmetry
