import Bridge.LocalRead

/-!
# The two exceptional summands of the equivariant unit count

The invariant summand in the twisted dual gives maps to the Tate line.
Maps from the twisted dual to that line are evaluations at fixed vectors.
No absolute irreducibility is needed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace ECPoints.Local.Euler
open OAI.NumberTheory.Transcendence Arith.LocalCoh
open Representation Function Module

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
  {N : Subgroup G} [N.Normal] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {μ : Representation (ZMod p) G V}
  {τ : Representation (ZMod p) G (ZMod p)} (F : Twists μ τ N)
  (t : N ≤ τ.ker)
local notation "k" => ZMod p
local notation "W" => Module.Dual k V
local notation "T" => QuotientGroup.lift N τ t

theorem fixed_iff (l : W) :
    l ∈ F.ρ.invariants ↔ ∀ g x, l (μ g x) = τ g (l x) := by
  rw [mem_invariants]
  constructor
  · intro h g x
    have e := (LinearMap.congr_fun (h (QuotientGroup.mk' N g)) (μ g x)).symm
    rw [F.dual,linHom_apply,LinearMap.comp_apply,LinearMap.comp_apply,← Module.End.mul_apply,
      ← map_mul,inv_mul_cancel,map_one,Module.End.one_apply] at e
    exact e
  · intro h u
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N u
    rw [F.dual,linHom_apply]
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.comp_apply,LinearMap.comp_apply,← h,← Module.End.mul_apply,
      ← map_mul,mul_inv_cancel,map_one,Module.End.one_apply]

def fixedDual : F.ρ.invariants ≃ₗ[k] IntertwiningMap μ τ where
  toFun l := ⟨l.val,fun g => LinearMap.ext ((fixed_iff F l).mp l.property g)⟩
  invFun a := ⟨a.toLinearMap,(fixed_iff F _).mpr (a.isIntertwining _ _)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (lc : IsLocallyConstant μ)

def evaluate : LinearMap.ker (delta lc) →ₗ[k] IntertwiningMap F.ρ T where
  toFun v := ⟨Module.Dual.eval k V v.val,fun h => by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N h
    have e : μ g⁻¹ v.val = v.val :=
      sub_eq_zero.mp (congrFun (congrArg Subtype.val (LinearMap.mem_ker.mp v.property)) g⁻¹)
    refine LinearMap.ext fun l => ?_
    change (F.ρ (QuotientGroup.mk' N g) l) v.val = τ g (l v.val)
    rw [F.dual,linHom_apply,LinearMap.comp_apply,LinearMap.comp_apply,e]⟩
  map_add' _ _ := IntertwiningMap.ext <| LinearMap.ext fun l => l.map_add _ _
  map_smul' _ _ := IntertwiningMap.ext <| LinearMap.ext fun l => l.map_smul _ _

variable [Finite V]

def evalEquiv : LinearMap.ker (delta lc) ≃ₗ[k] IntertwiningMap F.ρ T :=
  LinearEquiv.ofBijective (evaluate F t lc) (by
    constructor
    · intro v w e
      exact Subtype.ext <| (Module.evalEquiv k V).injective <| congrArg IntertwiningMap.toLinearMap e
    · intro f
      obtain ⟨v,hv⟩ := (Module.evalEquiv k V).surjective f.toLinearMap
      suffices v ∈ LinearMap.ker (delta lc) from ⟨⟨v,this⟩,IntertwiningMap.ext hv⟩
      refine LinearMap.mem_ker.mpr <| Subtype.ext <| funext fun g => sub_eq_zero.mpr ?_
      refine (Module.evalEquiv k V).injective (LinearMap.ext fun l => ?_)
      have e := f.isIntertwining _ _ (QuotientGroup.mk' N g⁻¹) l
      change f.toLinearMap (F.ρ (QuotientGroup.mk' N g⁻¹) l) = τ g⁻¹ (f.toLinearMap l) at e
      rw [← hv,F.dual,linHom_apply,inv_inv] at e
      change τ g⁻¹ (l (μ g v)) = τ g⁻¹ (l v) at e
      have eq := congrArg (τ g) e
      simp only [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply] at eq
      exact eq)

end ECPoints.Local.Euler
#print axioms ECPoints.Local.Euler.fixedDual
#print axioms ECPoints.Local.Euler.evalEquiv
