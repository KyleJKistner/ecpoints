import Selmer.WildDual
import Selmer.RowsDiagram

/-!
# Ordinary Euler characteristic on the actual positive complex

The local Euler formula over the degree-one p-adic field gives the
degree-zero and degree-two vanishing required at an ordinary site once
the positive H¹ and the coefficient line both have dimension one.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.WeilTower
open Primitive Bar ContinuousFibre ResidualRows Module

variable {k V G : Type*} [Field k] [AddCommGroup V] [Module k V] [Group G]
  {L : G →* Module.End k V} {N : G → Filter G} (P : Positive L N)

def third (L : G →* Module.End k V) : (G → G → V) →ₗ[k] (G → G → G → V) where
  toFun := d2 L
  map_add' a b := by
    funext g h l
    simp only [d2,Pi.add_apply,map_add]
    abel
  map_smul' t a := by
    funext g h l
    simp only [d2,Pi.smul_apply,map_smul,smul_add,smul_sub,RingHom.id_apply]

def cycles2 : Submodule k (G → G → V) := P.u2 ⊓ LinearMap.ker (third L)

def boundaries2 : Submodule k (cycles2 P) :=
  (P.u1.map (FibreSubgroup.coboundary L)).comap (cycles2 P).subtype

abbrev PositiveH2 := cycles2 P ⧸ boundaries2 P

/-- Local Euler characteristic for a residual ordinary submodule. -/
structure Euler (P : Positive L N) : Prop where
  finite : FiniteDimensional k (PositiveH2 P)
  formula : finrank k (FibreSubgroup.PositiveH1 P) =
    finrank k (P.u0 ⊓ LinearMap.ker (FibreSubgroup.principal L) : Submodule k V) +
      finrank k (PositiveH2 P) + finrank k P.u0

theorem Euler.vanishing [Finite V] (euler : Euler P) (ok : FibreSubgroup.AtPlace P)
    (dim : finrank k (FibreSubgroup.PositiveH1 P) = finrank k P.u0) :
    finrank k (LinearMap.ker (FibreSubgroup.principal L)) = 0 ∧ Erase P := by
  have h₀ : LinearMap.ker (FibreSubgroup.principal L) ≤ P.u0 :=
    fun x hx => ok.zero x (LinearMap.mem_ker.mp hx)
  have e := euler.formula
  rw [inf_eq_right.mpr h₀,dim] at e
  refine ⟨by omega,?_⟩
  intro z hz closed
  letI := euler.finite
  let w : cycles2 P := ⟨z,hz,LinearMap.mem_ker.mpr closed⟩
  have zero : (boundaries2 P).mkQ w = 0 := by
    by_contra h
    have pos := (finrank_pos_iff (R := k) (M := PositiveH2 P)).mpr ⟨_,_,h⟩
    omega
  exact (Submodule.Quotient.mk_eq_zero (boundaries2 P)).mp zero

end Selmer.WeilTower

#print axioms Selmer.WeilTower.Euler.vanishing
