import Bridge.EulerPlane
import Bridge.AllPlaces

/-!
# From Euler defects to the archive's dimensions

Use the pairing to identify the invariant vectors with maps to the Tate line.
Take the quotient by *continuous* coboundaries before computing H¹.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace ECPoints.Local.Euler
open OAI.NumberTheory.Transcendence Arith Arith.LocalCoh Modularity.Def Modularity.Def.LocalEP
open Representation Function Module
open Selmer ResidualRows
open scoped Topology

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
  (b : FieldBase p q G) {μ : Representation (ZMod p) G V}
  (B : V ≃ₗ[ZMod p] Module.Dual (ZMod p) V)
  (sim : ∀ g x y, B (μ g x) (μ g y) = b.T g (B x y))
  (lc : IsLocallyConstant μ)
local notation "k" => ZMod p

def boundary : V →ₗ[k] placeCycles μ (𝓝) :=
  (LinearEquiv.ofEq _ _ (LocalCup.cycles_eq μ).symm).toLinearMap ∘ₗ delta lc

omit [IsTopologicalGroup G] [Finite V] in
theorem range_boundary : LinearMap.range (boundary lc) = placeBoundaries μ (𝓝) := by
  ext z
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨v,rfl⟩
  · rintro ⟨v,h⟩
    exact ⟨v,Subtype.ext h.symm⟩

omit [IsTopologicalGroup G] [Finite V] in
theorem ker_boundary (v : V) :
    v ∈ LinearMap.ker (boundary lc) ↔ ∀ g, μ g v = v := by
  rw [LinearMap.mem_ker]
  constructor
  · intro e g
    exact sub_eq_zero.mp (congrFun (congrArg Subtype.val e) g)
  · intro h
    exact Subtype.ext (funext fun g => sub_eq_zero.mpr (h g))

def fixedMap : LinearMap.ker (boundary lc) →ₗ[k] IntertwiningMap μ b.T where
  toFun v := ⟨B v.val, fun g => LinearMap.ext fun y => by
    change B v.val (μ g y) = b.T g (B v.val y)
    exact ((congrArg (fun t => B t (μ g y)) ((ker_boundary lc v.val).mp v.property g)).symm).trans
      (sim g v.val y)⟩
  map_add' v w := IntertwiningMap.ext (map_add B v.val w.val)
  map_smul' a v := IntertwiningMap.ext (map_smul B a v.val)

def fixedEquiv : LinearMap.ker (boundary lc) ≃ₗ[k] IntertwiningMap μ b.T :=
  LinearEquiv.ofBijective (fixedMap b B sim lc) (by
    constructor
    · intro v w e
      exact Subtype.ext (B.injective (congrArg IntertwiningMap.toLinearMap e))
    · intro f
      obtain ⟨v,hv⟩ := B.surjective f.toLinearMap
      suffices v ∈ LinearMap.ker (boundary lc) from ⟨⟨v,this⟩,IntertwiningMap.ext hv⟩
      refine (ker_boundary lc v).mpr fun g => B.injective (LinearMap.ext fun x => ?_)
      have h : μ g (μ g⁻¹ x) = x := by rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one]; rfl
      calc
        B (μ g v) x = B (μ g v) (μ g (μ g⁻¹ x)) := by rw [h]
        _ = b.T g (B v (μ g⁻¹ x)) := sim g v _
        _ = B v (μ g (μ g⁻¹ x)) := by rw [hv]; exact (f.isIntertwining _ _ g _).symm
        _ = B v x := by rw [h])

include sim lc in
theorem rank (dim : finrank k V = 2) (zero : D b.deg μ = 0) :
    finrank k (PlaceH1 μ (𝓝)) = 2 * (finrank k (H μ) + b.deg) := by
  have fin : Finite (placeCycles μ (𝓝)) := by rw [LocalCup.cycles_eq]; exact Top.finiteZ b lc
  have h₁ := (placeBoundaries μ (𝓝)).finrank_quotient_add_finrank
  have h₂ := (boundary lc).finrank_range_add_finrank_ker
  have h₃ := (LinearEquiv.ofEq _ _ (LocalCup.cycles_eq μ)).finrank_eq
  have h₄ := (fixedEquiv b B sim lc).finrank_eq.trans (Top.top_dim b SESUpgrade.assemblyStep lc).symm
  rw [range_boundary,h₄,dim] at h₂
  rw [D,dim] at zero
  unfold PlaceH1
  omega

end ECPoints.Local.Euler

#print axioms ECPoints.Local.Euler.fixedEquiv
#print axioms ECPoints.Local.Euler.rank
