import MRField.Release.ScoutResidualRow
import MRField.Release.ScoutDefectAugment

/-!
# The two kernels in the dimension argument

A locally constant choice giving a zero coboundary is fixed by the
whole decomposition group. The row annihilator, regarded again as
a subspace of global functions, keeps the independence properties.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
namespace MRScout.Residual
open OAI.NumberTheory.Transcendence Arith Arith.Local
open ECPoints.Global ECPoints.Global.Procyclic ECPoints.Global.Cyclic
open Selmer Selmer.Primitive Selmer.Bar Selmer.ScalarRealization Filter Topology Function Module
open scoped Classical

variable {B : IntermediateField ℚ ℂ} [NumberField B] {p : ℕ} [Fact p.Prime]
    {H : Type} [AddCommGroup H] [Module (ZMod p) H]
    (a : GK B →* H ≃ₗ[ZMod p] H)
local notation "k" => ZMod p
local notation "D" => Dual k H
local notation "χ₀" => tateLine B p
local notation "id₀" => MonoidHom.id (GK B)

variable (odd : 2 < p) {J : Finset Point}
    (C : ∀ v : J, Submodule (ZMod p) (localGal B v.val.2 → H))
    (P : Submodule (ZMod p) (GK B → H))
    (W : Submodule (ZMod p) (GK B → Dual (ZMod p) H))
    (useP : ∀ x ∈ P, ∀ v : J, localize v.val x ∈ C v)
    (boundaries : ∀ v : J, ∀ t : H, cob a v.val t ∈ C v)
local notation "R" => Row C

variable {N : Subgroup (GK B)} {E : Set (FinPlace B)}
    (w : Relaxed a N E J W)

omit [NumberField B] in
theorem value_fixed (t : J → H) (ht : t ∈ LinearMap.ker (constants a C boundaries))
    (v : J) : t v ∈ localFixed a v.val := by
  intro g hg
  obtain ⟨i,rfl⟩ := hg
  have e : cob a v.val (t v) = 0 := congrArg (fun z : C v => z.val)
    (congrFun (LinearMap.mem_ker.mp ht) v)
  exact sub_eq_zero.mp (congrFun e i)

omit [NumberField B] in
theorem constants_rank [FiniteDimensional k H] :
    finrank k (LinearMap.ker (constants a C boundaries)) ≤
      ∑ v : J, finrank k (localFixed a v.val) := by
  let Z := LinearMap.ker (constants a C boundaries)
  let f : Z →ₗ[k] ((v : J) → localFixed a v.val) :=
    LinearMap.pi fun v => ((LinearMap.proj v).comp Z.subtype).codRestrict _
      (fun t => value_fixed a C boundaries t.val t.property v)
  have inj : Injective f := by
    intro t u e
    exact Subtype.ext (funext fun v => congrArg (fun z : localFixed a v.val => z.val)
      (congrFun e v))
  have : ∀ v : J, Module.Free k (localFixed a v.val) := fun v =>
    Module.Free.of_divisionRing k _
  have h := LinearMap.finrank_le_finrank_of_injective inj
  rwa [Module.finrank_pi_fintype] at h

def annihilator : Submodule k (GK B → D) :=
  (LinearMap.ker (testsAt odd C W)).map W.subtype

theorem annihilator_dim :
    finrank k (annihilator odd C W) = finrank k (LinearMap.ker (testsAt odd C W)) :=
  (Submodule.equivMapOfInjective W.subtype W.subtype_injective _).finrank_eq.symm

theorem annihilator_le : annihilator odd C W ≤ W := by
  rintro _ ⟨y,_,rfl⟩
  exact y.property

include w in
theorem keeps : Relaxed a N E J (annihilator odd C W) := by
  have := w.finite
  have le := annihilator_le odd C W
  exact ⟨Submodule.finiteDimensional_of_le le,fun z hz => w.crossed z (le hz),
    fun z hz => w.detected z (le hz),fun z hz => w.classes z (le hz),
    fun z hz => w.strict z (le hz),fun z hz => w.quiet z (le hz)⟩

theorem zero_locally (y : GK B → D) (hy : y ∈ annihilator odd C W) (v : J)
    (f : C v) : localPairing v.val odd y f.val = 0 := by
  obtain ⟨z,hz,rfl⟩ := hy
  exact at_one odd C W z hz v f

end MRScout.Residual
#print axioms MRScout.Residual.value_fixed
#print axioms MRScout.Residual.constants_rank
#print axioms MRScout.Residual.annihilator
#print axioms MRScout.Residual.annihilator_dim
#print axioms MRScout.Residual.annihilator_le
#print axioms MRScout.Residual.keeps
#print axioms MRScout.Residual.zero_locally
