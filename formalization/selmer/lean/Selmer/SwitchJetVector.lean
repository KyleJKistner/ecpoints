import Selmer.SwitchMatrix
import Selmer.JetCoeff

/-!
# The evaluated switch representation in jet coordinates

Separate a vector of dual numbers into its constant and first-order
vectors. The constant part of the twisting character can contain a
previous switch. The derivative of the inverse twist contributes the
negative sign in the action on the second vector.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing
open Matrix DualNumber TrivSqZeroExt Frobenius
open scoped Selmer.Pairing

/-- Regroup coordinates without changing scalars. -/
def flow (R I : Type*) [CommRing R] : (I → R[ε]) ≃ₗ[R[ε]] Jet.V R (I → R) where
  toFun x := Jet.mk R (fun i => (x i).fst) (fun i => (x i).snd)
  invFun y i := (Jet.fst y i,Jet.snd y i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by
    apply Jet.ext
    · rfl
    · exact funext fun i => DualNumber.snd_mul r (x i)

variable {R I Γ Λ κ : Type*} [CommRing R]

@[simp] theorem flow_fst (x : I → R[ε]) : Jet.fst (flow R I x) = fun i => (x i).fst := rfl

@[simp] theorem flow_snd (x : I → R[ε]) : Jet.snd (flow R I x) = fun i => (x i).snd := rfl

@[simp] theorem flow_constant (x : I → R) :
    flow R I ((algebraMap R R[ε]) ∘ x) = Jet.incl R x := rfl

variable [Fintype I]

/-- A matrix with constant coefficients acts separately on the two vectors. -/
theorem flow_mulVec (A : Matrix I I R) (x : I → R[ε]) :
    flow R I (A.map (algebraMap R R[ε]) *ᵥ x) =
      Jet.mk R (A *ᵥ Jet.fst (flow R I x)) (A *ᵥ Jet.snd (flow R I x)) := by
  apply Jet.ext <;> funext i
  · simp only [flow_fst,Jet.fst_mk,mulVec,dotProduct,fst_sum,fst_mul,
      Matrix.map_apply,algebraMap_eq_inl,fst_inl]
  · simp only [flow_snd,Jet.snd_mk,mulVec,dotProduct,snd_sum,DualNumber.snd_mul,
      Matrix.map_apply,algebraMap_eq_inl,fst_inl,snd_inl,zero_mul,add_zero]

variable [DecidableEq I] [StarRing R] [Group Γ]
  {f : Translation.Form R (I → R)}

/-- The cochain and direction may be given on a quotient of the group
on which the evaluated character acts. -/
theorem flow_twist_comp [Group Λ] (a : Λ →* Matrix I I R) (c : Cochain f Γ κ)
    (d : Boundary.Direction Γ R) (ψ : Λ →* R[ε]) (π : Λ →* Γ)
    (act : ∀ g x, c.L (π g) x = (ψ g).fst • (a g *ᵥ x))
    (slope : ∀ g, (ψ g).snd = -d.ψ (π g) * (ψ g).fst) (g : Λ) (x : I → R[ε]) :
    flow R I (twist ((algebraMap R R[ε]).mapMatrix.toMonoidHom.comp a) ψ g x) =
      (Jet.L c d).comp π g (flow R I x) := by
  change flow R I (ψ g • ((a g).map (algebraMap R R[ε]) *ᵥ x)) =
    Jet.L c d (π g) (flow R I x)
  rw [map_smul,flow_mulVec]
  apply Jet.ext
  · rw [Jet.fst_smul,Jet.fst_mk,Jet.fst_L,act]
  · rw [Jet.snd_smul,Jet.fst_mk,Jet.snd_mk,Jet.snd_L,act,act,slope,
      MulAction.mul_smul,neg_smul,sub_eq_add_neg]

theorem flow_twist (a : Γ →* Matrix I I R) (c : Cochain f Γ κ)
    (d : Boundary.Direction Γ R) (ψ : Γ →* R[ε])
    (act : ∀ g x, c.L g x = (ψ g).fst • (a g *ᵥ x))
    (slope : ∀ g, (ψ g).snd = -d.ψ g * (ψ g).fst) (g : Γ) (x : I → R[ε]) :
    flow R I (twist ((algebraMap R R[ε]).mapMatrix.toMonoidHom.comp a) ψ g x) =
      Jet.L c d g (flow R I x) :=
  flow_twist_comp a c d ψ (MonoidHom.id Γ) act slope g x

/-- At the initial switch the constant part of the character is one. -/
theorem flow_twist_one (a : Γ →* Matrix I I R) (c : Cochain f Γ κ)
    (d : Boundary.Direction Γ R) (ψ : Γ →* R[ε])
    (act : ∀ g x, c.L g x = a g *ᵥ x) (unit : ∀ g, (ψ g).fst = 1)
    (slope : ∀ g, (ψ g).snd = -d.ψ g) (g : Γ) (x : I → R[ε]) :
    flow R I (twist ((algebraMap R R[ε]).mapMatrix.toMonoidHom.comp a) ψ g x) =
      Jet.L c d g (flow R I x) :=
  flow_twist a c d ψ (fun g x => by rw [act,unit,one_smul])
    (fun g => by rw [slope,unit,mul_one]) g x

end Selmer.SwitchRing

#print axioms Selmer.SwitchRing.flow
#print axioms Selmer.SwitchRing.flow_constant
#print axioms Selmer.SwitchRing.flow_mulVec
#print axioms Selmer.SwitchRing.flow_twist_comp
#print axioms Selmer.SwitchRing.flow_twist
#print axioms Selmer.SwitchRing.flow_twist_one
