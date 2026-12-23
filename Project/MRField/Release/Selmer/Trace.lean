import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Prod

/-!
# Scalar truncation and the compact support trace

The two differentials around degree three suffice to compute H³. We keep the
degree-four term and use the signs of (A.1). At the active places the map of
fibres forgets local degree one, quotients degree two by actual boundaries
and is the identity in degree three. It induces a linear equivalence on H³.

The global dimension bound in degree three, reciprocity in degree two and an
invariant-one class are explicit inputs for (A.2). No arithmetic duality
theorem or construction of a bounded free model is assumed in the projection
argument.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.Trace

variable {R : Type*} [CommRing R]

section Quotients

variable {X Y Z : Type*}
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup Z] [Module R Z]
  (f : X →ₗ[R] Y) (g : X →ₗ[R] Z) (hf : Function.Surjective f)
  (hg : Function.Surjective g) (hk : LinearMap.ker f = LinearMap.ker g)

private def compareQuotients : Y ≃ₗ[R] Z :=
  (f.quotKerEquivOfSurjective hf).symm.trans
    ((Submodule.quotEquivOfEq _ _ hk).trans (g.quotKerEquivOfSurjective hg))

private theorem compareQuotients_apply (x : X) :
    compareQuotients f g hf hg hk (f x) = g x := by
  have h : (f.quotKerEquivOfSurjective hf).symm (f x) = (LinearMap.ker f).mkQ x :=
    (f.quotKerEquivOfSurjective hf).symm_apply_apply ((LinearMap.ker f).mkQ x)
  rw [compareQuotients, LinearEquiv.trans_apply, h]
  rfl

end Quotients

/-- Consecutive terms in degrees two, three and four, with the complex identity. -/
structure Window (R X Y Z : Type*) [CommRing R]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    [AddCommGroup Z] [Module R Z] where
  d2 : X →ₗ[R] Y
  d3 : Y →ₗ[R] Z
  sq : ∀ x, d3 (d2 x) = 0

namespace Window

variable {X Y Z : Type*}
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup Z] [Module R Z] (K : Window R X Y Z)

abbrev Cycles := LinearMap.ker K.d3

def boundary : X →ₗ[R] K.Cycles :=
  K.d2.codRestrict K.Cycles fun x => LinearMap.mem_ker.mpr (K.sq x)

abbrev H3 := K.Cycles ⧸ LinearMap.range K.boundary

def toH3 : K.Cycles →ₗ[R] K.H3 := (LinearMap.range K.boundary).mkQ

theorem toH3_surjective : Function.Surjective K.toH3 :=
  (LinearMap.range K.boundary).mkQ_surjective

theorem toH3_zero (y : K.Cycles) : K.toH3 y = 0 ↔ ∃ x, K.d2 x = y.val := by
  change Submodule.Quotient.mk y = (0 : K.H3) ↔ _
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  exact exists_congr fun _ => Subtype.ext_iff

theorem toH3_eq (y z : K.Cycles) :
    K.toH3 y = K.toH3 z ↔ ∃ x, K.d2 x = y.val - z.val := by
  rw [← sub_eq_zero, ← map_sub, K.toH3_zero]
  rfl

/-- The degree-three consequence of comparison with a model ending in degree
three. Here i ∘ p is the comparison through the model, and k,h are the two
components of its homotopy with the identity. -/
theorem split_of_comparison {M : Type*} [AddCommGroup M] [Module R M]
    (p : Y →ₗ[R] M) (i : M →ₗ[R] Y) (k : Y →ₗ[R] X) (h : Z →ₗ[R] Y)
    (hi : ∀ m, K.d3 (i m) = 0)
    (hom : ∀ y, y - i (p y) = K.d2 (k y) + h (K.d3 y)) :
    ∀ y, K.d3 (h (K.d3 y)) = K.d3 y := by
  intro y
  have e := congrArg K.d3 (hom y)
  rw [map_sub,hi,sub_zero,map_add,K.sq,zero_add] at e
  exact e.symm

variable (h : Z →ₗ[R] Y) (split : ∀ y, K.d3 (h (K.d3 y)) = K.d3 y)

/-- Remove a lift of the outgoing differential to get a genuine cycle. -/
def retract (split : ∀ y, K.d3 (h (K.d3 y)) = K.d3 y) : Y →ₗ[R] K.Cycles :=
  (LinearMap.id - h.comp K.d3).codRestrict K.Cycles fun y => by
    change K.d3 (y - h (K.d3 y)) = 0
    rw [map_sub,split,sub_self]

theorem retract_cycle (y : K.Cycles) : K.retract h split y.val = y := by
  apply Subtype.ext
  change y.val - h (K.d3 y.val) = y.val
  rw [LinearMap.mem_ker.mp y.property,map_zero,sub_zero]

/-- The sole nonzero component of a cochain map to R[-3]. -/
def liftTrace (split : ∀ y, K.d3 (h (K.d3 y)) = K.d3 y)
    (tr : K.H3 →ₗ[R] R) : Y →ₗ[R] R :=
  tr.comp (K.toH3.comp (K.retract h split))

theorem liftTrace_cycle (tr : K.H3 →ₗ[R] R) (y : K.Cycles) :
    K.liftTrace h split tr y.val = tr (K.toH3 y) := by
  change tr (K.toH3 (K.retract h split y.val)) = _
  rw [K.retract_cycle]

theorem liftTrace_boundary (tr : K.H3 →ₗ[R] R) (x : X) :
    K.liftTrace h split tr (K.d2 x) = 0 := by
  change K.liftTrace h split tr (K.boundary x).val = 0
  rw [K.liftTrace_cycle, (K.toH3_zero _).mpr ⟨x,rfl⟩,map_zero]

/-- Two maps to R[-3] are homotopic precisely when their degree-three
components agree on cycles. In the reverse implication the homotopy is
given explicitly by (t − u) ∘ h. -/
theorem homotopic_iff (hs : ∀ y, K.d3 (h (K.d3 y)) = K.d3 y)
    (t u : Y →ₗ[R] R) :
    (∃ H : Z →ₗ[R] R, ∀ y, t y - u y = H (K.d3 y)) ↔
      ∀ y : K.Cycles, t y.val = u y.val := by
  constructor
  · rintro ⟨H,hH⟩ y
    apply sub_eq_zero.mp
    rw [hH,LinearMap.mem_ker.mp y.property,map_zero]
  · intro agree
    refine ⟨(t - u).comp h, fun y => ?_⟩
    have e : (t - u) (y - h (K.d3 y)) = 0 :=
      sub_eq_zero.mpr (agree (K.retract h hs y))
    exact sub_eq_zero.mp ((map_sub (t - u) y (h (K.d3 y))).symm.trans e)

/-- On a complex ending in degree three, every linear map on H³ has a
unique strict representative. The splitting and the homotopies are zero. -/
theorem top_trace (top : ∀ y, K.d3 y = 0) (tr : K.H3 →ₗ[R] R) :
    ∃! t : Y →ₗ[R] R, (∀ x, t (K.d2 x) = 0) ∧
      ∀ y : K.Cycles, t y.val = tr (K.toH3 y) := by
  have hs : ∀ y, K.d3 ((0 : Z →ₗ[R] Y) (K.d3 y)) = K.d3 y := fun y =>
    (top _).trans (top y).symm
  refine ⟨K.liftTrace 0 hs tr, ⟨K.liftTrace_boundary 0 hs tr, K.liftTrace_cycle 0 hs tr⟩, ?_⟩
  intro u hu
  exact LinearMap.ext fun y =>
    (hu.2 ⟨y,top y⟩).trans (K.liftTrace_cycle 0 hs tr ⟨y,top y⟩).symm

end Window

/-- Group all active local targets into A, and the unchanged ones into U.
The local degree-three term L₃ includes both groups of places. -/
structure Scalar (R C₂ C₃ C₄ U₁ U₂ A₁ A₂ L₃ : Type*) [CommRing R]
    [AddCommGroup C₂] [Module R C₂] [AddCommGroup C₃] [Module R C₃]
    [AddCommGroup C₄] [Module R C₄] [AddCommGroup U₁] [Module R U₁]
    [AddCommGroup U₂] [Module R U₂] [AddCommGroup A₁] [Module R A₁]
    [AddCommGroup A₂] [Module R A₂] [AddCommGroup L₃] [Module R L₃] where
  dC2 : C₂ →ₗ[R] C₃
  dC3 : C₃ →ₗ[R] C₄
  dU : U₁ →ₗ[R] U₂
  dA : A₁ →ₗ[R] A₂
  dL : U₂ × A₂ →ₗ[R] L₃
  loc2 : C₂ →ₗ[R] U₂ × A₂
  loc3 : C₃ →ₗ[R] L₃
  global_sq : ∀ b, dC3 (dC2 b) = 0
  local_sq : ∀ u a, dL (dU u, dA a) = 0
  chain : ∀ b, loc3 (dC2 b) = dL (loc2 b)

namespace Scalar

variable {C₂ C₃ C₄ U₁ U₂ A₁ A₂ L₃ : Type*}
  [AddCommGroup C₂] [Module R C₂] [AddCommGroup C₃] [Module R C₃]
  [AddCommGroup C₄] [Module R C₄] [AddCommGroup U₁] [Module R U₁]
  [AddCommGroup U₂] [Module R U₂] [AddCommGroup A₁] [Module R A₁]
  [AddCommGroup A₂] [Module R A₂] [AddCommGroup L₃] [Module R L₃]
  (S : Scalar R C₂ C₃ C₄ U₁ U₂ A₁ A₂ L₃)

def fullD2 : C₂ × U₁ × A₁ →ₗ[R] C₃ × U₂ × A₂ :=
  (S.dC2.comp (LinearMap.fst R _ _)).prod
    (S.loc2.comp (LinearMap.fst R _ _) -
      (S.dU.prodMap S.dA).comp (LinearMap.snd R _ _))

def fullD3 : C₃ × U₂ × A₂ →ₗ[R] C₄ × L₃ :=
  (S.dC3.comp (LinearMap.fst R _ _)).prod
    (S.loc3.comp (LinearMap.fst R _ _) - S.dL.comp (LinearMap.snd R _ _))

/-- Ordinary compact support, with no truncation. -/
def full : Window R (C₂ × U₁ × A₁) (C₃ × U₂ × A₂) (C₄ × L₃) where
  d2 := S.fullD2
  d3 := S.fullD3
  sq := by
    rintro ⟨b,u,a⟩
    change (S.dC3 (S.dC2 b), S.loc3 (S.dC2 b) - S.dL (S.loc2 b - (S.dU u, S.dA a))) = 0
    rw [S.global_sq, S.chain, map_sub, S.local_sq, sub_zero, sub_self]
    rfl

theorem full_d2 (b : C₂) (u : U₁) (a : A₁) :
    S.full.d2 (b,u,a) = (S.dC2 b, S.loc2 b - (S.dU u, S.dA a)) := rfl

theorem full_d3 (c : C₃) (z : U₂ × A₂) :
    S.full.d3 (c,z) = (S.dC3 c, S.loc3 c - S.dL z) := rfl

abbrev ActiveQuot := A₂ ⧸ LinearMap.range S.dA

def q : A₂ →ₗ[R] S.ActiveQuot := (LinearMap.range S.dA).mkQ

theorem q_eq (a a' : A₂) : S.q a = S.q a' ↔ ∃ t, S.dA t = a - a' :=
  (Submodule.Quotient.eq _).trans LinearMap.mem_range

theorem q_boundary (a : A₁) : S.q (S.dA a) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr ⟨a,rfl⟩

/-- The local differential in degree two descends since d² vanishes. -/
def truncLocal : U₂ × S.ActiveQuot →ₗ[R] L₃ :=
  (S.dL.comp (LinearMap.inl R U₂ A₂)).coprod
    ((LinearMap.range S.dA).liftQ (S.dL.comp (LinearMap.inr R U₂ A₂)) (by
      rintro _ ⟨a,rfl⟩
      change S.dL (0, S.dA a) = 0
      simpa only [map_zero] using S.local_sq 0 a))

theorem truncLocal_apply (u : U₂) (a : A₂) :
    S.truncLocal (u, S.q a) = S.dL (u,a) := by
  change S.dL (u,0) + S.dL (0,a) = _
  rw [← map_add]
  simp

def project3 : C₃ × U₂ × A₂ →ₗ[R] C₃ × U₂ × S.ActiveQuot :=
  LinearMap.id.prodMap (LinearMap.id.prodMap S.q)

theorem project3_apply (c : C₃) (u : U₂) (a : A₂) :
    S.project3 (c,u,a) = (c,u,S.q a) := rfl

theorem project3_surjective : Function.Surjective S.project3 := by
  rintro ⟨c,u,q⟩
  obtain ⟨a,rfl⟩ := (LinearMap.range S.dA).mkQ_surjective q
  exact ⟨(c,u,a), rfl⟩

def truncD2 : C₂ × U₁ →ₗ[R] C₃ × U₂ × S.ActiveQuot :=
  S.project3.comp (S.full.d2.comp (LinearMap.id.prodMap (LinearMap.inl R U₁ A₁)))

def truncD3 : C₃ × U₂ × S.ActiveQuot →ₗ[R] C₄ × L₃ :=
  (S.dC3.comp (LinearMap.fst R _ _)).prod
    (S.loc3.comp (LinearMap.fst R _ _) - S.truncLocal.comp (LinearMap.snd R _ _))

theorem truncD3_project (y : C₃ × U₂ × A₂) :
    S.truncD3 (S.project3 y) = S.full.d3 y := by
  rcases y with ⟨c,u,a⟩
  change (S.dC3 c, S.loc3 c - S.truncLocal (u,S.q a)) = _
  rw [S.truncLocal_apply]
  rfl

/-- The active degree-one summand has disappeared from fibre degree two. -/
def trunc : Window R (C₂ × U₁) (C₃ × U₂ × S.ActiveQuot) (C₄ × L₃) where
  d2 := S.truncD2
  d3 := S.truncD3
  sq := by
    rintro ⟨b,u⟩
    change S.truncD3 (S.project3 (S.full.d2 (b,u,0))) = 0
    rw [S.truncD3_project, S.full.sq]

theorem trunc_d2 (b : C₂) (u : U₁) :
    S.trunc.d2 (b,u) = (S.dC2 b, (S.loc2 b).1 - S.dU u, S.q (S.loc2 b).2) := by
  change (S.dC2 b, (S.loc2 b).1 - S.dU u, S.q ((S.loc2 b).2 - S.dA 0)) = _
  rw [map_zero, sub_zero]

/-- Projection in degree two is the forgetful map (b,u,a) ↦ (b,u). -/
theorem project_d2 (b : C₂) (u : U₁) (a : A₁) :
    S.project3 (S.full.d2 (b,u,a)) = S.trunc.d2 (b,u) := by
  rw [S.trunc_d2]
  change (S.dC2 b, (S.loc2 b).1 - S.dU u, S.q ((S.loc2 b).2 - S.dA a)) = _
  rw [map_sub, S.q_boundary, sub_zero]

theorem project_d3 (y : C₃ × U₂ × A₂) :
    S.trunc.d3 (S.project3 y) = S.full.d3 y := S.truncD3_project y

/-- A witness for a boundary downstairs lifts to a witness upstairs. Equality of
the active components modulo boundaries supplies the missing degree-one term. -/
theorem project_boundary_iff (y : C₃ × U₂ × A₂) :
    (∃ x, S.trunc.d2 x = S.project3 y) ↔ ∃ x, S.full.d2 x = y := by
  rcases y with ⟨c,v,z⟩
  constructor
  · rintro ⟨⟨b,u⟩,h⟩
    rw [S.trunc_d2, S.project3_apply, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨a,ha⟩ := (S.q_eq _ _).mp h.2.2
    refine ⟨(b,u,a), ?_⟩
    change (S.dC2 b, (S.loc2 b).1 - S.dU u, (S.loc2 b).2 - S.dA a) = (c,v,z)
    rw [h.1,h.2.1,ha,sub_sub_cancel]
  · rintro ⟨⟨b,u,a⟩,h⟩
    exact ⟨(b,u), (S.project_d2 b u a).symm.trans (congrArg S.project3 h)⟩

def projectCycles : S.full.Cycles →ₗ[R] S.trunc.Cycles :=
  (S.project3.comp S.full.Cycles.subtype).codRestrict S.trunc.Cycles fun y => by
    change S.trunc.d3 (S.project3 y.val) = 0
    rw [S.project_d3]
    exact y.property

theorem projectCycles_surjective : Function.Surjective S.projectCycles := by
  rintro ⟨y,hy⟩
  obtain ⟨x,rfl⟩ := S.project3_surjective y
  refine ⟨⟨x, ?_⟩, rfl⟩
  change S.full.d3 x = 0
  rw [← S.project_d3]
  exact hy

theorem projection_kernel :
    LinearMap.ker S.full.toH3 = LinearMap.ker (S.trunc.toH3.comp S.projectCycles) := by
  apply Submodule.ext
  intro y
  rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.comp_apply,
    S.full.toH3_zero, S.trunc.toH3_zero]
  exact (S.project_boundary_iff y.val).symm

/-- The actual projection of scalar fibres induces an isomorphism on H³.
No vanishing condition on global H³ is needed for this comparison. -/
def truncationEquiv : S.full.H3 ≃ₗ[R] S.trunc.H3 :=
  compareQuotients S.full.toH3 (S.trunc.toH3.comp S.projectCycles)
    S.full.toH3_surjective (S.trunc.toH3_surjective.comp S.projectCycles_surjective)
    S.projection_kernel

theorem truncationEquiv_class (y : S.full.Cycles) :
    S.truncationEquiv (S.full.toH3 y) = S.trunc.toH3 (S.projectCycles y) :=
  compareQuotients_apply S.full.toH3 (S.trunc.toH3.comp S.projectCycles)
    S.full.toH3_surjective (S.trunc.toH3_surjective.comp S.projectCycles_surjective)
    S.projection_kernel y

theorem truncationEquiv_representative (c : C₃) (u : U₂) (a : A₂)
    (h : S.full.d3 (c,u,a) = 0) :
    S.truncationEquiv (S.full.toH3 ⟨(c,u,a), h⟩) =
      S.trunc.toH3 ⟨(c,u,S.q a), (S.project_d3 (c,u,a)).trans h⟩ :=
  S.truncationEquiv_class ⟨(c,u,a), h⟩

/-- A local two-cycle gives the compactly supported three-cycle (0,z). -/
def localCycle : LinearMap.ker S.dL →ₗ[R] S.full.Cycles :=
  ((LinearMap.inr R C₃ (U₂ × A₂)).comp (LinearMap.ker S.dL).subtype).codRestrict
    S.full.Cycles fun z => by
      change S.full.d3 (0,z.val) = 0
      rw [S.full_d3, map_zero, map_zero, LinearMap.mem_ker.mp z.property, sub_zero]
      rfl

def localClass : LinearMap.ker S.dL →ₗ[R] S.trunc.H3 :=
  S.truncationEquiv.toLinearMap.comp (S.full.toH3.comp S.localCycle)

theorem localClass_apply (z : LinearMap.ker S.dL) :
    S.localClass z = S.trunc.toH3 (S.projectCycles (S.localCycle z)) :=
  S.truncationEquiv_class _

/-- Exactness at local H², expressed entirely in terms of representatives. -/
theorem localClass_zero (z : LinearMap.ker S.dL) :
    S.localClass z = 0 ↔ ∃ b u a, S.dC2 b = 0 ∧ S.loc2 b - (S.dU u,S.dA a) = z.val := by
  change S.truncationEquiv (S.full.toH3 (S.localCycle z)) = 0 ↔ _
  rw [EmbeddingLike.map_eq_zero_iff, S.full.toH3_zero]
  change (∃ x, S.full.d2 x = (0,z.val)) ↔ _
  simp only [Prod.exists, S.full_d2, Prod.mk.injEq]

/-- Killing the global component of a representative by the boundary of
(b,0,0) leaves the local cocycle z − loc₂ b. -/
theorem reduce_to_local (c : C₃) (z : U₂ × A₂) (h : S.full.d3 (c,z) = 0)
    (b : C₂) (hb : S.dC2 b = c) :
    ∃ w : LinearMap.ker S.dL, w.val = z - S.loc2 b ∧
      S.localClass w = S.truncationEquiv (S.full.toH3 ⟨(c,z),h⟩) := by
  have hz : S.loc3 c = S.dL z := by
    rw [S.full_d3] at h
    exact sub_eq_zero.mp (congrArg Prod.snd h)
  have hw : S.dL (z - S.loc2 b) = 0 := by
    rw [map_sub, ← S.chain, hb, hz, sub_self]
  let w : LinearMap.ker S.dL := ⟨z - S.loc2 b,hw⟩
  refine ⟨w,rfl,?_⟩
  change S.truncationEquiv (S.full.toH3 (S.localCycle w)) = _
  symm
  apply congrArg S.truncationEquiv
  apply (S.full.toH3_eq _ _).mpr
  refine ⟨(b,0,0),?_⟩
  change S.full.d2 (b,0,0) = (c - 0, z - (z - S.loc2 b))
  rw [S.full_d2,hb,map_zero,map_zero,sub_zero,sub_sub_cancel]
  exact Prod.ext rfl (sub_zero _)

/-- The input global vanishing is the surjectivity of d² onto global 3-cycles. -/
theorem localClass_surjective (hglobal : ∀ c, S.dC3 c = 0 → ∃ b, S.dC2 b = c) :
    Function.Surjective S.localClass := by
  intro y
  obtain ⟨x,rfl⟩ := S.truncationEquiv.surjective y
  obtain ⟨⟨⟨c,z⟩,h⟩,rfl⟩ := S.full.toH3_surjective x
  have hc : S.dC3 c = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp h)
  obtain ⟨b,hb⟩ := hglobal c hc
  obtain ⟨w,_,hw⟩ := S.reduce_to_local c z h b hb
  exact ⟨w,hw⟩

/-- Normalize on the sum of local invariants. The reciprocity input identifies
its zero locus with local boundaries plus restrictions of global two-cycles.
A local class of invariant one supplies surjectivity over the coefficient ring. -/
theorem normalized_trace (inv : LinearMap.ker S.dL →ₗ[R] R)
    (hglobal : ∀ c, S.dC3 c = 0 → ∃ b, S.dC2 b = c)
    (recip : ∀ z, inv z = 0 ↔
      ∃ b u a, S.dC2 b = 0 ∧ S.loc2 b - (S.dU u,S.dA a) = z.val)
    (unit : ∃ z, inv z = 1) :
    ∃! tr : S.trunc.H3 ≃ₗ[R] R, ∀ z, tr (S.localClass z) = inv z := by
  have hf := S.localClass_surjective hglobal
  have hg : Function.Surjective inv := by
    obtain ⟨z,hz⟩ := unit
    intro r
    exact ⟨r • z, by rw [map_smul,hz,smul_eq_mul,mul_one]⟩
  have hk : LinearMap.ker S.localClass = LinearMap.ker inv := by
    apply Submodule.ext
    intro z
    exact (S.localClass_zero z).trans (recip z).symm
  refine ⟨compareQuotients S.localClass inv hf hg hk,
    compareQuotients_apply S.localClass inv hf hg hk, ?_⟩
  intro tr htr
  apply LinearEquiv.ext
  intro x
  obtain ⟨z,rfl⟩ := hf x
  rw [htr,compareQuotients_apply]

/-- The two requirements on a cochain representative of (A.2). -/
def IsTrace (inv : LinearMap.ker S.dL →ₗ[R] R)
    (t : C₃ × U₂ × S.ActiveQuot →ₗ[R] R) : Prop :=
  (∀ x, t (S.trunc.d2 x) = 0) ∧
  ∀ z : LinearMap.ker S.dL, t (0,z.val.1,S.q z.val.2) = inv z

/-- This is the boundary identity for the compact support cup product. -/
theorem trace_boundary (inv : LinearMap.ker S.dL →ₗ[R] R)
    (t : C₃ × U₂ × S.ActiveQuot →ₗ[R] R) (ht : S.IsTrace inv t) (b : C₂) (u : U₁) :
    t (S.dC2 b, ((S.loc2 b).1,S.q (S.loc2 b).2) - (S.dU u,0)) = 0 := by
  have e := ht.1 (b,u)
  rw [S.trunc_d2] at e
  change t (S.dC2 b, (S.loc2 b).1 - S.dU u, S.q (S.loc2 b).2 - 0) = 0
  rw [sub_zero]
  exact e

theorem trace_agree (inv : LinearMap.ker S.dL →ₗ[R] R)
    (hglobal : ∀ c, S.dC3 c = 0 → ∃ b, S.dC2 b = c)
    (t u : C₃ × U₂ × S.ActiveQuot →ₗ[R] R)
    (ht : S.IsTrace inv t) (hu : S.IsTrace inv u) (y : S.trunc.Cycles) :
    t y.val = u y.val := by
  obtain ⟨z,hz⟩ := S.localClass_surjective hglobal (S.trunc.toH3 y)
  rw [S.localClass_apply, S.trunc.toH3_eq] at hz
  obtain ⟨x,hx⟩ := hz
  have eval : ∀ v, S.IsTrace inv v → v y.val = inv z := by
    intro v hv
    have e := hv.1 x
    rw [hx, map_sub] at e
    exact (sub_eq_zero.mp e).symm.trans (hv.2 z)
  exact (eval t ht).trans (eval u hu).symm

/-- The scalar trace exists at the cochain level and is unique up to the
explicit homotopy through degree four. The split hypothesis follows from a
bounded comparison by Window.split_of_comparison. -/
theorem normalized_chain_trace (inv : LinearMap.ker S.dL →ₗ[R] R)
    (hglobal : ∀ c, S.dC3 c = 0 → ∃ b, S.dC2 b = c)
    (recip : ∀ z, inv z = 0 ↔
      ∃ b u a, S.dC2 b = 0 ∧ S.loc2 b - (S.dU u,S.dA a) = z.val)
    (unit : ∃ z, inv z = 1)
    (h : C₄ × L₃ →ₗ[R] C₃ × U₂ × S.ActiveQuot)
    (split : ∀ y, S.trunc.d3 (h (S.trunc.d3 y)) = S.trunc.d3 y) :
    ∃ t, S.IsTrace inv t ∧ ∀ u, S.IsTrace inv u →
      ∃ H : C₄ × L₃ →ₗ[R] R, ∀ y, t y - u y = H (S.trunc.d3 y) := by
  obtain ⟨tr,htr,_⟩ := S.normalized_trace inv hglobal recip unit
  let t := S.trunc.liftTrace h split tr.toLinearMap
  have ht : S.IsTrace inv t := by
    refine ⟨S.trunc.liftTrace_boundary h split tr.toLinearMap, fun z => ?_⟩
    change t (S.projectCycles (S.localCycle z)).val = inv z
    exact (S.trunc.liftTrace_cycle h split tr.toLinearMap _).trans
      ((congrArg tr (S.localClass_apply z)).symm.trans (htr z))
  refine ⟨t,ht,fun u hu => ?_⟩
  exact (S.trunc.homotopic_iff h split t u).mpr (S.trace_agree inv hglobal t u ht hu)

end Scalar

/-- Compatibility across precisions, or across sets of places. Given an
induced semilinear map on H³, it suffices to check the invariant-one class.
No flatness or surjectivity of the change of coefficients is used. -/
theorem trace_change {B M N : Type*} [CommRing B] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module B N] (φ : R →+* B) (f : M →ₛₗ[φ] N)
    (tr : M ≃ₗ[R] R) (tr' : N →ₗ[B] B) (p : M)
    (hp : tr p = 1) (hf : tr' (f p) = 1) (x : M) : tr' (f x) = φ (tr x) := by
  have hx : tr x • p = x := by
    apply tr.injective
    rw [map_smul,hp,smul_eq_mul,mul_one]
  calc
    tr' (f x) = tr' (f (tr x • p)) := congrArg (fun y => tr' (f y)) hx.symm
    _ = φ (tr x) := by rw [map_smulₛₗ,map_smul,hf,smul_eq_mul,mul_one]

end Selmer.Trace

#print axioms Selmer.Trace.Scalar.truncationEquiv
#print axioms Selmer.Trace.Scalar.truncationEquiv_representative
#print axioms Selmer.Trace.Scalar.normalized_trace
#print axioms Selmer.Trace.Scalar.normalized_chain_trace
#print axioms Selmer.Trace.Window.top_trace
#print axioms Selmer.Trace.trace_change
