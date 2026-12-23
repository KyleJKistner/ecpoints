import MRField.Release.Selmer.ContinuousFibreDiagram
import MRField.Release.Selmer.ProjectiveTablesContinuous

/-!
# Projectivity of the continuous Selmer fibre

A positive line gives all continuous cochains valued in that line, and
a two-term embedded local condition gives two images of projective
modules. Finite products then give projectivity of each fibre term.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Selmer.ContinuousFibre
open Filter Primitive Boundary Bar

variable {G V E : Type*} [CommRing E] [AddCommGroup V] [Module E V]

def values1Iso (U : Submodule E V) (N : G → Filter G) :
    c1 E U N ≃ₗ[E] values1 U N where
  toFun x := ⟨fun g => (x.val g).val,
    fun g => (x.property g).mono fun _ h => congrArg Subtype.val h,
    fun g => (x.val g).property⟩
  invFun x := ⟨fun g => ⟨x.val g,x.property.2 g⟩,
    fun g => (x.property.1 g).mono fun _ h => Subtype.ext h⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def values2Iso (U : Submodule E V) (N : G → Filter G) :
    c2 E U N ≃ₗ[E] values2 U N where
  toFun x := ⟨fun g h => (x.val g h).val,by
    intro g h
    obtain ⟨A,ha,B,hb,t⟩ := x.property g h
    exact ⟨A,ha,B,hb, fun _ a _ b => congrArg Subtype.val (t _ a _ b)⟩,
    fun g h => (x.val g h).property⟩
  invFun x := ⟨fun g h => ⟨x.val g h,x.property.2 g h⟩,by
    intro g h
    obtain ⟨A,ha,B,hb,t⟩ := x.property.1 g h
    exact ⟨A,ha,B,hb, fun _ a _ b => Subtype.ext (t _ a _ b)⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def values3Iso (U : Submodule E V) (N : G → Filter G) :
    c3 E U N ≃ₗ[E] values3 U N where
  toFun x := ⟨fun g h k => (x.val g h k).val,by
    intro g h k
    obtain ⟨A,ha,B,hb,C,hc,t⟩ := x.property g h k
    exact ⟨A,ha,B,hb,C,hc, fun _ a _ b _ c => congrArg Subtype.val (t _ a _ b _ c)⟩,
    fun g h k => (x.val g h k).property⟩
  invFun x := ⟨fun g h k => ⟨x.val g h k,x.property.2 g h k⟩,by
    intro g h k
    obtain ⟨A,ha,B,hb,C,hc,t⟩ := x.property.1 g h k
    exact ⟨A,ha,B,hb,C,hc, fun _ a _ b _ c => Subtype.ext (t _ a _ b _ c)⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Group G] {N : G → Filter G} {L : G →* Module.End E V}
namespace Positive

structure Terms (p : Positive L N) : Prop where
  p0 : Module.Projective E p.u0
  p1 : Module.Projective E p.u1
  p2 : Module.Projective E p.u2
  p3 : Module.Projective E p.u3

theorem ordinary_terms (k : Type*) [Field k] [Algebra k E] [FiniteDimensional k E]
    (mul : MulCont N) (act : LC₁ N L) (U : Submodule E V)
    (stable : ∀ g w, w ∈ U → L g w ∈ U)
    [Module.Free E U] [Module.Finite E U] :
    (ordinary mul act U stable).Terms := by
  letI : Module.Projective E (c1 E U N) := ProjectiveTables.c1_projective k N
  letI : Module.Projective E (c2 E U N) := ProjectiveTables.c2_projective k N
  letI : Module.Projective E (c3 E U N) := ProjectiveTables.c3_projective k N
  exact ⟨inferInstanceAs (Module.Projective E U),
    Module.Projective.of_equiv (values1Iso U N),
    Module.Projective.of_equiv (values2Iso U N),
    Module.Projective.of_equiv (values3Iso U N)⟩

theorem short_terms {P Q : Type*} [AddCommGroup P] [Module E P] [AddCommGroup Q] [Module E Q]
    (a : P →ₗ[E] V) (b : Q →ₗ[E] (G → V)) (δ : P →ₗ[E] Q)
    (lc : ∀ y, LC₁ N (b y)) (chain : ∀ x, d0 L (a x) = b (δ x))
    (closed : ∀ y, d1 L (b y) = 0)
    [Module.Projective E P] [Module.Projective E Q]
    (ha : Function.Injective a) (hb : Function.Injective b) :
    (short a b δ lc chain closed).Terms := by
  refine ⟨Module.Projective.of_equiv (LinearEquiv.ofInjective a ha),
    Module.Projective.of_equiv (LinearEquiv.ofInjective b hb),?_,?_⟩
  · change Module.Projective E (⊥ : Submodule E (G → G → V))
    infer_instance
  · change Module.Projective E (⊥ : Submodule E (G → G → G → V))
    infer_instance

theorem silent_terms (L : G →* Module.End E V) (N : G → Filter G) :
    (silent L N).Terms := by
  constructor <;> dsimp only [silent] <;> infer_instance

end Positive

namespace Diagram

variable {S : Type*} {A : Sites G S} {O : ∀ v, A.D v → Filter (A.D v)}
    (F : Diagram A L N O) [Fintype S]
    (k : Type*) [Field k] [Algebra k E] [FiniteDimensional k E]
    [Module.Free E V] [Module.Finite E V]
    (pos : ∀ v, (F.pos v).Terms)

attribute [local instance] ProjectiveTables.prod ProjectiveTables.pi

include pos in
omit [Module.Finite E V] in
theorem projective_B : Module.Projective E F.B := by
  letI : ∀ v, Module.Projective E (F.pos v).u0 := fun v => (pos v).p0
  letI : Module.Projective E (⊤ : Submodule E V) :=
    Module.Projective.of_equiv Submodule.topEquiv.symm
  unfold B
  infer_instance

include k pos in
theorem projective_X : Module.Projective E F.X := by
  letI : ∀ v, Module.Projective E (F.pos v).u1 := fun v => (pos v).p1
  letI : Module.Projective E (S → V) := ProjectiveTables.pi_module (fun _ : S => V)
  letI : Module.Projective E (⊤ : Submodule E (S → V)) :=
    Module.Projective.of_equiv Submodule.topEquiv.symm
  letI : Module.Projective E (c1 E V N) := ProjectiveTables.c1_projective k N
  unfold X
  infer_instance

include k pos in
theorem projective_Y : Module.Projective E F.Y := by
  letI : ∀ v, Module.Projective E (F.pos v).u2 := fun v => (pos v).p2
  letI : ∀ v, Module.Projective E (c1 E V (O v)) := fun v =>
    ProjectiveTables.c1_projective k (O v)
  letI : Module.Projective E (c2 E V N) := ProjectiveTables.c2_projective k N
  unfold Y
  infer_instance

include k pos in
theorem projective_Z : Module.Projective E F.Z := by
  letI : ∀ v, Module.Projective E (F.pos v).u3 := fun v => (pos v).p3
  letI : ∀ v, Module.Projective E (c2 E V (O v)) := fun v =>
    ProjectiveTables.c2_projective k (O v)
  letI : Module.Projective E (c3 E V N) := ProjectiveTables.c3_projective k N
  unfold Z
  infer_instance

end Diagram
end Selmer.ContinuousFibre

#print axioms Selmer.ContinuousFibre.Positive.ordinary_terms
#print axioms Selmer.ContinuousFibre.Positive.short_terms
#print axioms Selmer.ContinuousFibre.Positive.silent_terms
#print axioms Selmer.ContinuousFibre.Diagram.projective_B
#print axioms Selmer.ContinuousFibre.Diagram.projective_X
#print axioms Selmer.ContinuousFibre.Diagram.projective_Y
#print axioms Selmer.ContinuousFibre.Diagram.projective_Z
