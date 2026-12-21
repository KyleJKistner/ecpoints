import Bridge.HaarFiniteJetKernel
import Bridge.CurveJoint

/-!
# The actual elliptic-curve joint-image theorem on a quotient

Pull the residual tuple back to the absolute rational Galois group.
The existing elliptic-curve theorem then covers both possible residual
image orders under the single irreducibility hypothesis. Push the
result down to the joint kernel used in the old-ring comparison.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 6600
set_option maxErrors 6

namespace ECPoints.Conductor.HaarFinite

open Selmer Translation ECPoints.Curve
open SAV OAI.NumberTheory.RankCircuits.XL North Reef Gal

variable {G H ι : Type*} [Group G] [CommGroup H] [Fintype ι]
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
local notation "k" => ZMod p.val

theorem curve_joint_on_quotient (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (π : GQ →* G) (onto : Function.Surjective π)
    (A : G →* Module.End (k) ((k) × (k))) (χ : G →* H)
    (b : Coordinates p)
    (act : ∀ g x, A (π g) (b x) = b (residual E p g x))
    (X : G → ι → (k) × (k))
    (cocycle : ∀ g h i, X (g * h) i = X g i + A g (X h i))
    (indep : ∀ a : ι → (k), (∃ w, ∀ g, combine a X g = A g w - w) → a = 0) :
    Function.Surjective (fun u : jointKernel A χ => X u.val) := by
  let Y (g : GQ) (i : ι) := b.symm (X (π g) i)
  have hY (g : GQ) (i : ι) : b (Y g i) = X (π g) i := b.apply_symm_apply _
  have hc (g h : GQ) (i : ι) :
      Y (g * h) i = Y g i + residual E p g (Y h i) := by
    apply b.injective
    rw [hY, map_mul, cocycle, map_add, hY, ← act, hY]
  have hindep (a : ι → (k))
      (h : ∃ w, ∀ g, ∑ i, a i • Y g i = residual E p g w - w) : a = 0 := by
    obtain ⟨w, hw⟩ := h
    apply indep a
    refine ⟨b w, fun g => ?_⟩
    obtain ⟨g, rfl⟩ := onto g
    have he := congrArg b (hw g)
    rw [map_sum, map_sub, ← act] at he
    simp only [map_smul, hY] at he
    exact he
  intro y
  obtain ⟨u, hu, hχ, hy⟩ := residual_joint_values E p hp hi (χ.comp π) Y hc hindep
    (fun i => b.symm (y i))
  have hm : π u ∈ jointKernel A χ := by
    rw [jointKernel, MonoidHom.mem_ker]
    refine Prod.ext ?_ hχ
    change A.toHomUnits (π u) = 1
    apply Units.ext
    change A (π u) = 1
    apply LinearMap.ext
    intro v
    obtain ⟨v, rfl⟩ := b.surjective v
    rw [act, hu, Module.End.one_apply, Module.End.one_apply]
  refine ⟨⟨π u, hm⟩, ?_⟩
  funext i
  change X (π u) i = y i
  rw [← hY, hy, b.apply_symm_apply]

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.curve_joint_on_quotient
