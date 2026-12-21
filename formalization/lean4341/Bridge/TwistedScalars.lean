import Bridge.LocalRead

/-!
# Twisted conjugation on the scalar cocycles

The actions on V* and on continuous additive characters descend through
any open normal subgroup fixing V and the Tate line pointwise.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ECPoints.Local.Euler

open OAI.NumberTheory.Transcendence Arith.LocalCoh
open Representation Module

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (N : Subgroup G) [N.Normal]
  {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {μ : Representation (ZMod p) G V} (τ : Representation (ZMod p) G (ZMod p))
local notation "k" => ZMod p
local notation "X" => Z (trivR k N)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem conjugate_mul (g : G) (m n : N) :
    conjugate g (m*n) = conjugate g m * conjugate g n := by
  apply Subtype.ext
  simp [conjugate,mul_assoc]

theorem continuous_conjugate (g : G) : Continuous (conjugate g : N → N) :=
  ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

def twisted : Representation k G X where
  toFun g :=
    { toFun := fun z =>
        ⟨fun n => τ g (z.val (conjugate g⁻¹ n)),
          (z.property.1.comp_continuous (continuous_conjugate N g⁻¹)).comp (τ g),fun x y => by
            dsimp only
            rw [conjugate_mul,z.property.2,map_add]; rfl⟩
      map_add' := fun a b => Subtype.ext (funext fun n => map_add (τ g) _ _)
      map_smul' := fun c a => Subtype.ext (funext fun n => map_smul (τ g) _ _) }
  map_one' := by
    refine LinearMap.ext fun z => Subtype.ext (funext fun n => ?_)
    change τ 1 (z.val (conjugate (1 : G)⁻¹ n)) = z.val n
    simp [conjugate]
  map_mul' g h := by
    refine LinearMap.ext fun z => Subtype.ext (funext fun n => ?_)
    change τ (g*h) (z.val (conjugate (g*h)⁻¹ n)) =
      τ g (τ h (z.val (conjugate h⁻¹ (conjugate g⁻¹ n))))
    simp [conjugate,mul_assoc]

theorem twisted_act (g : G) (z : X) (n : N) :
    (twisted N τ g z).val (conjugate g n) = τ g (z.val n) := by
  change τ g (z.val (conjugate g⁻¹ (conjugate g n))) = _
  simp [conjugate,mul_assoc]

theorem twisted_trivial (t : N ≤ τ.ker) : N ≤ (twisted N τ).ker := by
  intro g hg
  rw [MonoidHom.mem_ker]
  let u : N := ⟨g,hg⟩
  refine LinearMap.ext fun z => Subtype.ext (funext fun n => ?_)
  change τ g (z.val (conjugate g⁻¹ n)) = z.val n
  have e : conjugate g⁻¹ n = u⁻¹*n*u := Subtype.ext (by simp [u,conjugate])
  rw [e,MonoidHom.mem_ker.mp (t hg),Module.End.one_apply]
  have h (x y : N) : z.val (x*y) = z.val y + z.val x := z.property.2 x y
  have h' := h u⁻¹ u
  have h₀ := h 1 1
  rw [one_mul] at h₀
  have zero : z.val 1 = 0 := by exact (add_left_cancel (h₀.symm.trans (add_zero _).symm))
  rw [inv_mul_cancel,zero] at h'
  rw [h,h,add_left_comm,← h',add_zero]

omit [TopologicalSpace G] [IsTopologicalGroup G] [N.Normal] in
theorem dual_trivial (tr : N ≤ μ.ker) (t : N ≤ τ.ker) : N ≤ (μ.linHom τ).ker := by
  intro g hg
  rw [MonoidHom.mem_ker]
  refine LinearMap.ext fun l => ?_
  rw [linHom_apply,MonoidHom.mem_ker.mp (t hg),MonoidHom.mem_ker.mp (tr (N.inv_mem hg))]
  rfl

def twists (tr : N ≤ μ.ker) (t : N ≤ τ.ker) : Twists μ τ N where
  ρ := QuotientGroup.lift N _ (dual_trivial N τ tr t)
  ν := QuotientGroup.lift N _ (twisted_trivial N τ t)
  dual _ := rfl
  act := twisted_act N τ

end ECPoints.Local.Euler
#print axioms ECPoints.Local.Euler.twists
