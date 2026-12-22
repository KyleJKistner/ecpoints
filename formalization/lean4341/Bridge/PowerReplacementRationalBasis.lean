import Bridge.PowerReplacementRationalCyclePair

/-!
# Redundant cocycles do not change simultaneous local vanishing

Evaluation modulo (g-1) is a linear function of a global class for every
g (not just elements acting trivially). Consequently an independent
subtuple suffices, simultaneously for all Frobenius elements, even if the
original recording field retains the full dependent tuple.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 125000

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Pairs
open Filter
open scoped Topology Classical
open ECPoints.Curve.Record OAI.NumberTheory.RankCircuits XL North Reef
open ECPoints.Exclusion.PrimeIdeals
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open Module IntermediateField NumberField
open Selmer Selmer.FibreSubgroup

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    {m : ℕ} (z : Fin m → Cycle E p)
local notation "L₀" => residual E p
local notation "B₀" => boundaries (L₀) (𝓝)

def residue (g : GQ) :
    residualH1 E p →ₗ[ZMod p] (Leaf p ⧸ LinearMap.range ((L₀) g - 1)) :=
  (B₀).liftQ ((LinearMap.range ((L₀) g - 1)).mkQ.comp
    ((LinearMap.proj g).comp (cycles (L₀) (𝓝)).subtype)) (by
      rintro c ⟨w,hw⟩
      change Bar.d0 (L₀) w = c.val at hw
      change (LinearMap.range ((L₀) g - 1)).mkQ (c.val g) = 0
      rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,LinearMap.mem_range]
      exact ⟨w,congrFun hw g⟩)

theorem residue_zero (i : Fin m) (g : GQ) :
    classes E p z i ∈ LinearMap.ker (residue E p g) ↔
      ∃ x, (L₀) g x - x = values E p z g i := by
  rw [LinearMap.mem_ker]
  change (LinearMap.range ((L₀) g - 1)).mkQ (values E p z g i) = 0 ↔ _
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,LinearMap.mem_range]
  rfl

theorem subtuple : ∃ b ≤ m, ∃ j : Fin b → Fin m,
    LinearIndependent (ZMod p) (classes E p (z ∘ j)) ∧
    ∀ g, Vanish E p z g ↔ Vanish E p (z ∘ j) g := by
  obtain ⟨s,_,_,span,li⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty (ZMod p) (classes E p z)) (Set.empty_subset Set.univ)
  let f := (Fintype.equivFin s).symm
  let j : Fin (Fintype.card s) → Fin m := Subtype.val ∘ f
  have h : Fintype.card s ≤ m := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective
      (Subtype.val : s → Fin m) Subtype.val_injective
  refine ⟨_,h,j,li.linearIndependent.comp f f.injective,?_⟩
  intro g
  refine ⟨fun hv i => hv (j i),fun hv i => (residue_zero E p z i g).mp ?_⟩
  have hker : Submodule.span (ZMod p) (classes E p z '' s) ≤
      LinearMap.ker (residue E p g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨b,hb⟩ := f.surjective ⟨a,ha⟩
    have he : j b = a := congrArg Subtype.val hb
    rw [← he]
    exact (residue_zero E p z (j b) g).mpr (hv b)
  exact hker (span ⟨i,Set.mem_univ _,rfl⟩)

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Pairs

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Pairs.residue
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Pairs.residue_zero
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Pairs.subtuple
