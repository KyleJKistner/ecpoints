import MRField.Release.Bridge.ProcyclicExtension
import OAI.NumberTheory.Transcendence.Arith.Local.Degree

/-!
# Vanishing in degree two for the profinite completion of the integers

For a finite coefficient module with arbitrary continuous action we
lift arithmetic Frobenius to the crossed extension and take profinite
powers. This gives a continuous primitive with any prescribed value
at the generator. No cocycle normalization or trivial action is required.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace ECPoints.Global.Procyclic
open OAI.NumberTheory.Transcendence
open Function Selmer Selmer.Bar Selmer.Primitive
open scoped Topology

local notation "Γ" => Multiplicative ZHat
local notation "F" => (Multiplicative.ofAdd (1 : ZHat))

/-- The finite reduction maps separate points of the profinite integers. -/
theorem totallyDisconnected : TotallyDisconnectedSpace Γ := by
  change TotallyDisconnectedSpace ZHat
  constructor
  intro s _ hs x hx y hy
  refine ZHat.eq_of_mod fun m _ => ?_
  exact (hs.image _ (ZHat.continuous_mod m).continuousOn).subsingleton
    ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩

attribute [local instance] totallyDisconnected

variable {k V : Type} [CommRing k] [AddCommGroup V] [Module k V] [Finite V]
  {L : Γ →* Module.End k V} {z : Γ → Γ → V} (C : Cycle L z)

namespace Cycle

section Discrete
variable [TopologicalSpace V] [DiscreteTopology V]

/-- Lift arithmetic Frobenius, then take its profinite powers. -/
def lift (a : V) : Γ →* Crossed C :=
  ZHat.powHom (Crossed.mk C (-a) F)

theorem continuous_lift (a : V) : Continuous (C.lift a) :=
  ZHat.continuous_powHom _

@[simp] theorem lift_frob (a : V) : C.lift a F = Crossed.mk C (-a) F :=
  ZHat.pow_one _

/-- The powers project to the identity on the whole quotient. -/
theorem proj_lift (a : V) (g : Γ) : Crossed.proj C (C.lift a g) = g := by
  have h : (Crossed.proj C).comp (C.lift a) = MonoidHom.id Γ := by
    rw [ZHat.eq_powHom ((Crossed.proj C).comp (C.lift a))
        ((Crossed.continuous_proj C).comp (C.continuous_lift a)),
      ZHat.eq_powHom (MonoidHom.id Γ) continuous_id]
    simp
  exact DFunLike.congr_fun h g

/-- A primitive with prescribed value a on arithmetic Frobenius. -/
def primitive (a : V) (g : Γ) : V := -Crossed.fst C (C.lift a g)

theorem continuous_primitive (a : V) : Continuous (C.primitive a) :=
  ((Crossed.continuous_fst C).comp (C.continuous_lift a)).neg

@[simp] theorem primitive_frob (a : V) : C.primitive a F = a := by
  rw [primitive, C.lift_frob, Crossed.fst_mk, neg_neg]

@[simp] theorem primitive_one (a : V) : C.primitive a 1 = z 1 1 := by
  rw [primitive, map_one, Crossed.fst_one, neg_neg]

theorem d1_primitive (a : V) : d1 L (C.primitive a) = z := by
  funext g h
  simp only [d1, primitive, map_neg, map_mul, Crossed.fst_mul_proj, C.proj_lift]
  abel

end Discrete

include C in
/-- Archive formulation, without requiring a topology on the coefficient space. -/
theorem exists_primitive (a : V) :
    ∃ b : Γ → V, LC₁ (𝓝) b ∧ d1 L b = z ∧ b F = a ∧ b 1 = z 1 1 := by
  let : TopologicalSpace V := ⊥
  let : DiscreteTopology V := ⟨rfl⟩
  refine ⟨C.primitive a, ?_, C.d1_primitive a, C.primitive_frob a, C.primitive_one a⟩
  exact (IsLocallyConstant.iff_eventually_eq _).mp
    ((IsLocallyConstant.iff_continuous _).mpr (C.continuous_primitive a))

end Cycle
end ECPoints.Global.Procyclic
#print axioms ECPoints.Global.Procyclic.Cycle.proj_lift
#print axioms ECPoints.Global.Procyclic.Cycle.exists_primitive
