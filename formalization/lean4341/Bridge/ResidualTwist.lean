import Bridge.IntegralResidual
import Bridge.Statement

/-!
# Minimal presentations have the specified residual dimension
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
namespace ECPoints.Conductor
open ECPoints.Statement

theorem residual_presentation (p : Nat.Primes) (k d : ℕ) (Y : SkewHerm p k d)
    {M : Type} [AddCommGroup M] [Module (CycloRing p k) M]
    (e : skewCoker Y ≃ₗ[CycloRing p k] M) : residualDim p k M = d := by
  let : Module (ZMod p.val) (M ⧸ Global.Adic.tangent (Coef.standard p.val k).C M) :=
    AddCommGroup.zmodModule (fun q => by
      induction q using Submodule.Quotient.induction_on with
      | _ x =>
        change Submodule.Quotient.mk (p.val • x) = 0
        rw [Submodule.Quotient.mk_eq_zero, ← Nat.cast_smul_eq_nsmul (CycloRing p k)]
        exact Submodule.smul_mem_smul (Ideal.subset_span (by simp)) Submodule.mem_top)
  exact (Global.Adic.dimension (Coef.standard p.val k).C Y.1 Y.2.1 e).trans
    (Fintype.card_fin d)

end ECPoints.Conductor

#print axioms ECPoints.Conductor.residual_presentation
