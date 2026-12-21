import Bridge.SylowFlag
import Selmer.ArithInvLift

/-!
# The direct sum of the trivial and Tate lines

In its coset power the diagonal Tate eigenvector is paired to one by
a fixed vector, with the cardinality of the coset set inverted once.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace ECPoints.Global.SplitPlane
open Selmer Primitive Boundary ContinuousFibre
open Function Module Representation
open OAI.NumberTheory.Transcendence.Modularity.Def.LocalEP
open scoped Topology

variable {k Ω X : Type} [Field k] [Group Ω]

def mult (k : Type) [Field k] : k ≃ₗ[k] Module.Dual k k where
  toFun := LinearMap.mul k k
  invFun f := f 1
  left_inv x := mul_one x
  right_inv f := LinearMap.ext fun x => by
    change f 1 * x = f x
    rw [mul_comm,← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]
  map_add' := map_add _
  map_smul' := map_smul _

def rep (χ : Ω →* k) : Representation k Ω (k × k) :=
  (Representation.trivial k Ω k).prod (ArithInv.scalar χ)

variable (χ : Ω →* k)

theorem act (g : Ω) (x : k × k) : rep χ g x = (x.1,χ g * x.2) := rfl

theorem ker_le : χ.ker ≤ (rep χ).ker := by
  intro g hg
  rw [MonoidHom.mem_ker] at hg ⊢
  apply LinearMap.ext
  intro x
  rw [act,hg,one_mul]
  rfl

theorem dimension : finrank k (k × k) = 2 := by
  rw [Module.finrank_prod,Module.finrank_self]

variable [StarRing k] [TrivialStar k]

theorem scale (g : Ω) (x y : k × k) :
    (Hyper.form (mult k)).pair (rep χ g x) (rep χ g y) =
      χ g * (Hyper.form (mult k)).pair x y := by
  change x.1 * (χ g * y.2) - y.1 * (χ g * x.2) = χ g * (x.1 * y.2 - y.1 * x.2)
  ring

variable (X) [MulAction Ω X]

omit [StarRing k] [TrivialStar k] in
theorem eigen (g : Ω) :
    permute (rep χ) X g (fun _ => (0,1)) = χ g • (fun _ => (0,1)) := by
  funext x
  change (0,χ g * 1) = (χ g * 0,χ g * 1)
  rw [mul_zero]

variable [Fintype X] [Finite k]

def fixed : (permute (rep χ) X).invariants :=
  ⟨fun _ => ((Fintype.card X : k)⁻¹,0),fun g => funext fun _ => by
    change ((Fintype.card X : k)⁻¹,χ g * 0) = ((Fintype.card X : k)⁻¹,0)
    rw [mul_zero]⟩

omit [StarRing k] [TrivialStar k] in
theorem one (unit : (Fintype.card X : k) ≠ 0) :
    Diagonal.perfect X (Hyper.perfect (mult k)) (fixed X χ).val (fun _ => (0,1)) = 1 := by
  change (∑ _ : X, ((Fintype.card X : k)⁻¹ * 1 - 0 * 0)) = 1
  rw [mul_one,zero_mul,sub_zero,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_inv_cancel₀ unit]

variable {S : Type} [TopologicalSpace Ω] {A : Sites Ω S}
  [∀ v, TopologicalSpace (A.D v)] {V : Type} [AddCommGroup V] [Module k V]
  {μ : Representation k Ω V} (G : Diagram A μ (𝓝) (fun _ => 𝓝))

def diagram (lc : LC₁ (𝓝) χ) : Diagram A (rep χ) (𝓝) (fun _ => 𝓝) where
  mul := G.mul
  local_mul := G.local_mul
  loc := G.loc
  act := fun g => (lc g).mono fun h e => LinearMap.ext fun x => by
    change χ h = χ g at e
    rw [act,act,e]
  pos := fun _ => Positive.silent _ _

end ECPoints.Global.SplitPlane

#print axioms ECPoints.Global.SplitPlane.one
