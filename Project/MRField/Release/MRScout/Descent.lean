import MRField.Release.MRScout.Defect
import Mathlib.Topology.Algebra.Group.Basic

/-!
Bounded descent without a spectral sequence.

q : G → Γ is a fixed quotient with a normalized section s. A linear family
b of equivariant homomorphisms on ker q is evaluated on ambient elements
only when they belong to the kernel. Values elsewhere can be set to zero.
A cocycle of the full group is obtained after imposing at most
|Γ|² · dim M homogeneous equations on the parameter space.
-/

noncomputable section
set_option autoImplicit false
namespace MRScout.Descent

open LinearMap Module

variable {G Γ : Type*} [Group G] [Group Γ]
  {k V M : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup M] [Module k M] (q : G →* Γ) (s : Γ → G)
  (b : G → V →ₗ[k] M)

def part (g : G) := g * (s (q g))⁻¹
def factor (i j : Γ) := s i * s j * (s (i*j))⁻¹
def obstruction : V →ₗ[k] (Γ × Γ → M) := LinearMap.pi (fun ij => b (factor s ij.1 ij.2))
def lift : V →ₗ[k] (G → M) := LinearMap.pi (fun g => b (part q s g))

theorem restrict (h1 : s 1 = 1) (v : V) (x : G) (hx : q x = 1) :
    lift q s b v x = b x v := by
  change b (part q s x) v = _
  rw [part, hx, h1, inv_one, mul_one]

theorem valid (hs : Function.RightInverse s q)
    (act : Γ → M → M)
    (add : ∀ x y, q x = 1 → q y = 1 → ∀ v, b (x*y) v = b x v + b y v)
    (equiv : ∀ i x, q x = 1 → ∀ v, b (s i * x * (s i)⁻¹) v = act i (b x v))
    {v : V} (hv : v ∈ LinearMap.ker (obstruction s b)) (g h : G) :
    lift q s b v (g*h) = lift q s b v g + act (q g) (lift q s b v h) := by
  have hp (x : G) : q (part q s x) = 1 := by simp [part, hs _]
  have hc : q (s (q g) * part q s h * (s (q g))⁻¹) = 1 := by simp [hp, hs _]
  have hf : q (factor s (q g) (q h)) = 1 := by simp [factor, hs _]
  have hzero : b (factor s (q g) (q h)) v = 0 :=
    congrFun (LinearMap.mem_ker.mp hv) (q g,q h)
  have he : part q s (g*h) =
      part q s g * (s (q g) * part q s h * (s (q g))⁻¹) * factor s (q g) (q h) := by
    simp [part, factor, mul_assoc]
  change b (part q s (g*h)) v = b (part q s g) v + act (q g) (b (part q s h) v)
  rw [he, add _ _ (by rw [map_mul, hp, hc, one_mul]) hf, hzero, add_zero,
    add _ _ (hp g) hc, equiv _ _ (hp h)]

theorem lift_continuous [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace Γ] [DiscreteTopology Γ] [TopologicalSpace M]
    (hs : Function.RightInverse s q) (hq : Continuous q)
    (v : V) (hb : ContinuousOn (fun x => b x v) {x | q x = 1}) :
    Continuous (lift q s b v) := by
  have hpart : Continuous (part q s) :=
    continuous_id.mul (((continuous_of_discreteTopology (f := s)).comp hq).inv)
  exact hb.comp_continuous hpart (fun x => by simp [part, hs _])

theorem cost [Fintype Γ] [FiniteDimensional k V] [FiniteDimensional k M] :
    finrank k V ≤ finrank k (LinearMap.ker (obstruction s b)) +
      Fintype.card Γ * Fintype.card Γ * finrank k M := by
  have h := (obstruction s b).finrank_range_add_finrank_ker
  have h' := Submodule.finrank_le (LinearMap.range (obstruction s b))
  rw [Module.finrank_pi_fintype] at h'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, smul_eq_mul] at h'
  omega

end MRScout.Descent
