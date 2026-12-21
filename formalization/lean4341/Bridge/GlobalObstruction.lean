import Bridge.EulerTail
import Bridge.CompactRank

/-!
# Scalar reciprocity gives the full invariant-vector obstruction

For a finite family of sites, an independent family of equivariant
maps to the scalar line gives at least as many independent equations
on the image of global H². Only one site needs coefficient duality
in degree two for this lower bound. Work on the archive's actual
restriction map and its scalar reciprocity statement.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000

namespace ECPoints.Local.Tail
open Selmer Primitive ContinuousFibre ContinuousTail
open OAI.NumberTheory.Transcendence.Arith.LocalCoh
open scoped Topology

variable {k G V : Type} [Field k] [Group G] [TopologicalSpace G]
  [AddCommGroup V] [Module k V] {μ : Representation k G V}
  (m : MulCont (𝓝 : G → Filter G)) (a : LC₁ (𝓝) μ)

theorem comparison_cls (z : LinearMap.ker (diff m a 2)) :
    comparison m a (ArithDual.cls (diff m a 1) (diff m a 2) z) =
      cls μ (cycles m a z) := by
  unfold comparison sameKernel
  rw [LinearEquiv.trans_apply,LinearMap.quotKerEquivOfSurjective_symm_apply,
    LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk]
  rfl

end ECPoints.Local.Tail

namespace ECPoints.Global.Obstruction
open Selmer Primitive Boundary ContinuousFibre ContinuousTail ScalarRealization
open OAI.NumberTheory.Transcendence Arith Modularity.Def.LocalEP
open Function Module Representation ContinuousTail.Extension
open scoped Topology

variable {p : ℕ} [Fact p.Prime] {Γ V S X : Type} [Group Γ] [TopologicalSpace Γ]
  [AddCommGroup V] [Module (ZMod p) V]
  [AddCommGroup X] [Module (ZMod p) X]
  {A : Sites Γ S} [∀ v, TopologicalSpace (A.D v)]
  {μ : Representation (ZMod p) Γ V} {χ : Γ →* ZMod p}
local notation "k" => ZMod p

/-- Map any vector-valued two-cocycle to a scalar cocycle. No
assumption on scalar global H² is needed to construct its class. -/
def evaluatedCycle (f : V →ₗ[k] k) (hf : ∀ g x, f (μ g x) = χ g * f x)
    (z : LocalCoh.Z2 μ) : cycles χ (𝓝) :=
  ⟨fun g h => f (z.val g h),by
    rw [mem_cycles,LocalCup.lc_iff]
    refine ⟨z.property.1.comp f,?_⟩
    funext g h i
    have e := congrArg f (z.property.2 g h i)
    rw [map_add,map_add,hf] at e
    simp only [d₂,Pi.zero_apply,sub_add_eq_add_sub,sub_sub,sub_eq_zero]
    exact e⟩

variable (G : Diagram A μ (𝓝) (fun _ => 𝓝))
  (H : Conditions χ (𝓝)) (K : ∀ v, Conditions (χ.comp (A.loc v)) (𝓝))
  (I : ∀ v, (K v).H2 →ₗ[ZMod p] ZMod p)
  (b : ∀ v, LocalCup.TateTarget p (A.D v))
  (agree : ∀ v g, χ (A.loc v g) = ((b v).w g).val)
  (u : X →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p)
  (equiv : ∀ t g x, u t (μ g x) = χ g * u t x)

def localHom (v : S) :
    X →ₗ[k] IntertwiningMap (μ.comp (A.loc v)) (b v).T where
  toFun t := ⟨u t,fun g => LinearMap.ext fun y => by
    change u t (μ (A.loc v g) y) = ((b v).w g).val * u t y
    rw [equiv,agree]⟩
  map_add' t s := IntertwiningMap.ext (map_add u t s)
  map_smul' r t := IntertwiningMap.ext (map_smul u r t)

def localTest (v : S) : X →ₗ[k] LocalH2 G v →ₗ[k] k :=
  let out := (I v).comp (LocalCup.comparison (b v) (K v) (agree v)).symm.toLinearMap
  let src := (Local.Tail.comparison (G.local_mul v) (G.action v)).toLinearMap
  { toFun := fun t => (out.comp (hm (localHom b agree u equiv v t))).comp src
    map_add' := fun t s => LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply,map_add,LinearMap.add_apply]
    map_smul' := fun r t => LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply,map_smul,LinearMap.smul_apply,RingHom.id_apply] }

theorem localTest_injective [Finite V] (hu : Injective u) (v : S)
    (hi : Injective (I v)) :
    Injective (localTest G K I b agree u equiv v) := by
  intro t s he
  apply hu
  have e : localHom b agree u equiv v t = localHom b agree u equiv v s := by
    apply ((b v).hom ((IsLocallyConstant.iff_eventually_eq _).mpr (G.action v))).1
    refine LinearMap.ext fun y => ?_
    obtain ⟨x,rfl⟩ := (Local.Tail.comparison (G.local_mul v) (G.action v)).surjective y
    exact (LocalCup.comparison (b v) (K v) (agree v)).symm.injective
      (hi (LinearMap.congr_fun he x))
  exact congrArg IntertwiningMap.toLinearMap e

theorem localTest_res (v : S) (t : X) (z : LinearMap.ker (globalD G 2)) :
    localTest G K I b agree u equiv v t
      (restrictionH2 G (ArithDual.cls (globalD G 1) (globalD G 2) z) v) =
    I v (ScalarRealization.res (A.loc v) H (K v) (G.loc v) (H.cls
      (evaluatedCycle (u t) (equiv t) (Local.Tail.cycles G.mul G.act z)))) := by
  let y : LinearMap.ker (localD G v 2) := ⟨Extension.res G v 2 z.val,by
    rw [LinearMap.mem_ker,← res_comm,LinearMap.mem_ker.mp z.property,map_zero]⟩
  let c := LocalCup.comparison (b v) (K v) (agree v)
  apply congrArg (I v)
  change c.symm (hm (localHom b agree u equiv v t)
    (Local.Tail.comparison (G.local_mul v) (G.action v)
      (ArithDual.cls _ _ y))) = _
  apply (LinearEquiv.symm_apply_eq c).mpr
  rw [Local.Tail.comparison_cls,hm_cls]
  rfl



variable [Fintype S]

def test : X →ₗ[k] (∀ v, LocalH2 G v) →ₗ[k] k where
  toFun t :=
    { toFun := fun y => ∑ v, localTest G K I b agree u equiv v t (y v)
      map_add' := fun y z => by
        simp only [Pi.add_apply,map_add,Finset.sum_add_distrib]
      map_smul' := fun r z => by
        simp only [Pi.smul_apply,map_smul,Finset.smul_sum,RingHom.id_apply] }
  map_add' s t := LinearMap.ext fun y => by
    simp only [map_add,LinearMap.add_apply,Finset.sum_add_distrib]
    rfl
  map_smul' r t := LinearMap.ext fun y => by
    simp only [map_smul,LinearMap.smul_apply,RingHom.id_apply]
    exact Finset.smul_sum.symm

theorem test_single [DecidableEq S] (v : S) (x : LocalH2 G v) (t : X) :
    test G K I b agree u equiv t (Pi.single v x) =
      localTest G K I b agree u equiv v t x := by
  change ∑ w, localTest G K I b agree u equiv w t (Pi.single v x w) = _
  rw [Finset.sum_eq_single v,Pi.single_eq_same]
  · intro w _ ne
    rw [Pi.single_eq_of_ne ne,map_zero]
  · simp

theorem test_injective [Finite V] (hu : Injective u) (v : S) (hi : Injective (I v)) :
    Injective (test G K I b agree u equiv) := by
  classical
  intro s t h
  apply localTest_injective G K I b agree u equiv hu v hi
  apply LinearMap.ext
  intro x
  rw [← test_single,← test_single,h]

variable (recip : ∀ a : H.H2, ∑ v,
  I v (ScalarRealization.res (A.loc v) H (K v) (G.loc v) a) = 0)

include recip in
theorem vanishes (t : X) (x : H2 G) :
    test G K I b agree u equiv t (restrictionH2 G x) = 0 := by
  obtain ⟨z,rfl⟩ := ArithDual.cls_surjective (globalD G 1) (globalD G 2) x
  change ∑ v, localTest G K I b agree u equiv v t
    (restrictionH2 G (ArithDual.cls (globalD G 1) (globalD G 2) z) v) = 0
  simp_rw [localTest_res G H]
  exact recip _

include recip agree equiv in
theorem bound [Finite V] [FiniteDimensional k (∀ v, LocalH2 G v)]
    (hu : Injective u) (v : S) (hi : Injective (I v)) :
    finrank k X + finrank k (LinearMap.range (restrictionH2 G)) ≤
      finrank k (∀ v, LocalH2 G v) :=
  (CompactRank.annihilator _ _ (test_injective G K I b agree u equiv hu v hi)
    (vanishes G H K I b agree u equiv recip)).1

include recip agree equiv in
theorem image_iff [Finite V] [FiniteDimensional k (∀ v, LocalH2 G v)]
    (hu : Injective u) (v : S) (hi : Injective (I v))
    (eq : finrank k X + finrank k (LinearMap.range (restrictionH2 G)) =
      finrank k (∀ v, LocalH2 G v)) (a : ∀ v, LocalH2 G v) :
    a ∈ LinearMap.range (restrictionH2 G) ↔ ∀ x, test G K I b agree u equiv x a = 0 :=
  (CompactRank.annihilator _ _ (test_injective G K I b agree u equiv hu v hi)
    (vanishes G H K I b agree u equiv recip)).2 eq a

/- Pairing with fixed vectors. The input B may be non-alternating. -/
variable (B : V ≃ₗ[ZMod p] Module.Dual (ZMod p) V)
  (sim : ∀ g x y, B (μ g x) (μ g y) = χ g * B x y)

abbrev Fixed (μ : Representation k Γ V) := μ.invariants

def fixed : Fixed μ →ₗ[k] V →ₗ[k] k :=
  B.toLinearMap.comp μ.invariants.subtype

omit [TopologicalSpace Γ] in
theorem fixed_injective : Injective (fixed (μ := μ) B) :=
  B.injective.comp Subtype.val_injective

omit [TopologicalSpace Γ] in
include sim in
theorem fixed_equiv (t : Fixed μ) (g : Γ) (x : V) :
    fixed B t (μ g x) = χ g * fixed B t x := by
  change B t.val (μ g x) = χ g * B t.val x
  exact (congrArg (fun y => B y (μ g x)) (t.property g).symm).trans (sim g t.val x)

include recip agree sim in
theorem fixed_bound [Finite V] [FiniteDimensional k (∀ v, LocalH2 G v)]
    (v : S) (hi : Injective (I v)) :
    finrank k (Fixed μ) + finrank k (LinearMap.range (restrictionH2 G)) ≤
      finrank k (∀ v, LocalH2 G v) :=
  bound G H K I b agree (fixed B) (fixed_equiv B sim) recip (fixed_injective B) v hi

end ECPoints.Global.Obstruction

#print axioms ECPoints.Global.Obstruction.fixed_bound
#print axioms ECPoints.Global.Obstruction.image_iff
