import MRField.Release.ScoutAbVar
import MRField.LocalCondition

/-!
# Geometric endomorphisms on the actual trace twist

We work on the trace kernel, before taking primary torsion. In particular
the witnesses in `Change.test` are full geometric points. No divisibility
or finite-order assumption on such a witness is made here.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5800

namespace QADuality
open AlgebraicGeometry CategoryTheory MRField Orbit MRScout.Abelian
open scoped Classical

variable {k K B : Type} [Field k] [Field K] [Algebra k K] [Field B] [Algebra k B]
    (A : SAV.AbVar k) {p a : ℕ} [Fact p.Prime]
local notation "G" => SAV.GK K
local notation "V" => Change.fibre A p a K
local notation "D" => Change.D A p a K

/-- Action of a morphism over the base on every coordinate of the trace kernel. -/
def geom (p a : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra k K] :
    CategoryTheory.End (group A) →+* AddMonoid.End (Change.fibre A p a K) where
  toFun f := Orbit.map (LastStep p a) (action A (AlgebraicClosure K) f)
  map_zero' := by rw [map_zero]; rfl
  map_one' := by rw [map_one]; rfl
  map_add' f g := by rw [map_add]; rfl
  map_mul' f g := by rw [map_mul]; rfl

variable (f : CategoryTheory.End (group A))

theorem geom_apply (x : V) (i : Indices p a) :
    (geom A p a K f x).val i = on_points A f (AlgebraicClosure K) (x.val i) := rfl

theorem geom_delta (x : V) : geom A p a K f (D x) = D (geom A p a K f x) := by
  apply Subtype.ext
  funext i
  exact map_sub (on_points A f (AlgebraicClosure K))
    (x.val (generator (p^(a+1)) * i)) (x.val i)

theorem geom_embed (w : SAV.Lift k K B) (x : V) :
    Change.embed A p a w (geom A p a K f x) =
      geom A p a B f (Change.embed A p a w x) :=
  Subtype.ext (funext fun i => (on_points_natural A f w.top (x.val i)).symm)

variable (φ : SAV.GK K →* Indices p a) (hc : IsLocallyConstant φ)
local notation "τ" => Change.model A φ hc

theorem geom_stable : (τ).stable (geom A p a K f) := by
  intro g
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  funext i
  exact (on_points_natural A f (SAV.galHom k g) (x.val ((φ g)⁻¹ * i))).symm

/-- A ring of operators preserving every local test (even on arbitrary
cochains), as well as the global Galois action and the parameter. -/
structure Preserves (u : AddMonoid.End V) : Prop where
  comm : Commute u D
  stable : (τ).stable u
  test {E : Type} [Field E] [Algebra k E] (w : SAV.Lift k K E) {z : G → V} :
    z ∈ Change.test A φ hc w → (fun g => u (z g)) ∈ Change.test A φ hc w

theorem geom_preserves : Preserves A φ hc (geom A p a K f) where
  comm := AddMonoidHom.ext (geom_delta A f)
  stable := geom_stable A f φ hc
  test := by
    intro E _ _ w z hz
    obtain ⟨u,hu⟩ := hz
    refine ⟨geom A p a E f u,funext fun g => ?_⟩
    rw [DiscreteAction.boundary_map _ (geom_stable A f _ _),hu]
    exact (geom_embed A f w (z (w.res g))).symm

theorem delta_preserves : Preserves A φ hc D where
  comm := Commute.refl _
  stable := (ramified p a (pointAction A K) φ hc).stable
  test w := Change.closed_test A φ hc w

def ambient : Subring (AddMonoid.End V) where
  carrier := {u | Preserves A φ hc u}
  zero_mem' := ⟨Commute.zero_left _,fun _ => Commute.zero_right _,
    @fun _ _ _ w _ _ => AddSubgroup.zero_mem (Change.test A φ hc w)⟩
  one_mem' := ⟨Commute.one_left _,fun _ => Commute.one_right _,@fun _ _ _ _ _ h => h⟩
  add_mem' {u v} hu hv := by
    change Preserves A φ hc u at hu
    change Preserves A φ hc v at hv
    exact ⟨hu.comm.add_left hv.comm,fun g => (hu.stable g).add_right (hv.stable g),
      @fun _ _ _ w _ h => AddSubgroup.add_mem _ (hu.test w h) (hv.test w h)⟩
  neg_mem' {u} hu := by
    change Preserves A φ hc u at hu
    exact ⟨hu.comm.neg_left,fun g => (hu.stable g).neg_right,
      @fun _ _ _ w _ h => AddSubgroup.neg_mem _ (hu.test w h)⟩
  mul_mem' {u v} hu hv := by
    change Preserves A φ hc u at hu
    change Preserves A φ hc v at hv
    exact ⟨hu.comm.mul_left hv.comm,fun g => (hu.stable g).mul_right (hv.stable g),
      @fun _ _ _ w _ h => hu.test w (hv.test w h)⟩

namespace Preserves
variable {A φ hc} {u : AddMonoid.End (Change.fibre A p a K)} (h : Preserves A φ hc u)

include h in
theorem allowed {z : G → V} (hz : z ∈ Change.allowed A φ hc) :
    (fun g => u (z g)) ∈ Change.allowed A φ hc :=
  ⟨(τ).mapped h.stable hz.1, fun E _ _ _ w v => h.test _ (hz.2 E w v)⟩

include h in
theorem at_level {n : ℕ} {x : V} (hx : (D^n) x = 0) : (D^n) (u x) = 0 := by
  rw [← end_mul,(h.comm.pow_right n).symm.eq,end_mul,hx,map_zero]

/-- The induced map on the host's finite Selmer cocycles. -/
def selmer (n : ℕ) : AddMonoid.End (Change.selmer A φ hc n) where
  toFun z := ⟨⟨_,h.allowed z.val.property⟩,(Change.selmer_iff A φ hc _ n).mpr
    fun g => h.at_level ((Change.selmer_iff A φ hc _ n).mp z.property g)⟩
  map_zero' := Subtype.ext (Subtype.ext (funext fun _ => map_zero u))
  map_add' _ _ := Subtype.ext (Subtype.ext (funext fun _ => map_add u _ _))

/-- Kummer functoriality on the whole division tower. -/
def division (S : MRField.Division τ D) : MRField.Division τ D where
  y n := u (S.y n)
  fixed g := (DFunLike.congr_fun (h.stable g).eq _).trans (congrArg u (S.fixed g))
  step n := (DFunLike.congr_fun h.comm.symm.eq _).trans (congrArg u (S.step n))

theorem global (S : MRField.Division τ D) (n : ℕ) :
    h.selmer n (Change.global A φ hc S n) = Change.global A φ hc (h.division S) n :=
  Subtype.ext (Subtype.ext (funext fun g => ((τ).boundary_map h.stable (S.y n) g).symm))

end Preserves

/-- The global cyclotomic order acts by test-preserving operators. -/
def coeff : Coeff.O p a →ₐ[ℤ] ↥(ambient A φ hc) :=
  Coeff.realizes (⟨D,(delta_preserves A φ hc)⟩ + 1 : ambient A φ hc) (by
    apply Subtype.ext
    change (ambient A φ hc).subtype _ = (ambient A φ hc).subtype 0
    rw [map_sum,map_zero]
    simp only [map_pow,map_add,map_one,Subring.subtype_apply]
    change ∑ i ∈ Finset.range p, ((D+1) ^ (p^a)) ^ i = 0
    rw [Change.D,delta,sub_add_cancel]
    exact polynomial _ _ _)

theorem coeff_pi : (coeff A φ hc (Coeff.pi p a)).val = D := by
  rw [coeff,Coeff.realizes_pi,add_sub_cancel_right]

end QADuality
#print axioms QADuality.geom
#print axioms QADuality.geom_preserves
#print axioms QADuality.Preserves.allowed
#print axioms QADuality.Preserves.global
#print axioms QADuality.coeff_pi
