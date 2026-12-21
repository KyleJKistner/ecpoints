import Selmer.Trace
import Selmer.Normalize

/-!
# The scalar intermediate complex of (A.5)

Adjoin the unramified targets to a scalar compact support complex.
Omission induces an isomorphism in degree three, even when local H¹
is nonzero. Two pullbacks of traces killing boundaries then agree on
all three-cycles if they agree on a single invariant-one cycle.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.Omission
open Trace

variable {R X Y Z U V W J : Type*} [CommRing R]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup Z] [Module R Z] [AddCommGroup U] [Module R U]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [AddCommGroup J] [Module R J]

/-- X,Y,Z are degrees 2,3,4 of the old scalar complex. The additional
unramified local cochains in degrees 1,2,3,4 are U,V,W,J. -/
structure Extra (K : Window R X Y Z) (U V W J : Type*)
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] [AddCommGroup J] [Module R J] where
  d₁ : U →ₗ[R] V
  d₂ : V →ₗ[R] W
  d₃ : W →ₗ[R] J
  r₂ : X →ₗ[R] V
  r₃ : Y →ₗ[R] W
  r₄ : Z →ₗ[R] J
  square : ∀ u, d₂ (d₁ u) = 0
  chain₂ : ∀ x, r₃ (K.d2 x) = d₂ (r₂ x)
  chain₃ : ∀ y, r₄ (K.d3 y) = d₃ (r₃ y)
  exact₂ : ∀ v, d₂ v = 0 → ∃ u, d₁ u = v
  exact₃ : ∀ w, d₃ w = 0 → ∃ v, d₂ v = w

namespace Extra
variable {K : Window R X Y Z} (L : Extra K U V W J)

def added : Window R (X × U) (Y × V) (Z × W) where
  d2 := (K.d2.comp (LinearMap.fst _ _ _)).prod
    (L.r₂.comp (LinearMap.fst _ _ _) - L.d₁.comp (LinearMap.snd _ _ _))
  d3 := (K.d3.comp (LinearMap.fst _ _ _)).prod
    (L.r₃.comp (LinearMap.fst _ _ _) - L.d₂.comp (LinearMap.snd _ _ _))
  sq := by
    rintro ⟨x,u⟩
    change (K.d3 (K.d2 x), L.r₃ (K.d2 x) - L.d₂ (L.r₂ x - L.d₁ u)) = 0
    rw [K.sq, L.chain₂, map_sub, L.square, sub_zero, sub_self]
    rfl

theorem closed (z : L.added.Cycles) :
    K.d3 z.val.1 = 0 ∧ L.r₃ z.val.1 = L.d₂ z.val.2 := by
  have h : (K.d3 z.val.1, L.r₃ z.val.1 - L.d₂ z.val.2) = (0,0) := z.property
  exact ⟨(Prod.mk.inj h).1, sub_eq_zero.mp (Prod.mk.inj h).2⟩

def drop : L.added.Cycles →ₗ[R] K.Cycles :=
  ((LinearMap.fst _ _ _).comp L.added.Cycles.subtype).codRestrict K.Cycles
    fun z => (L.closed z).1

theorem onto : Function.Surjective L.drop := by
  intro y
  have h : L.d₃ (L.r₃ y.val) = 0 := by
    rw [← L.chain₃, LinearMap.mem_ker.mp y.property, map_zero]
  obtain ⟨v,hv⟩ := L.exact₃ _ h
  have hc : L.added.d3 (y.val,v) = 0 := by
    change (K.d3 y.val, L.r₃ y.val - L.d₂ v) = 0
    rw [LinearMap.mem_ker.mp y.property, hv, sub_self]
    rfl
  exact ⟨⟨(y.val,v),hc⟩,rfl⟩


theorem boundary_iff (z : L.added.Cycles) :
    L.added.toH3 z = 0 ↔ K.toH3 (L.drop z) = 0 := by
  rw [L.added.toH3_zero,K.toH3_zero]
  constructor
  · rintro ⟨⟨x,u⟩,h⟩
    exact ⟨x,congrArg Prod.fst h⟩
  · rintro ⟨x,hx⟩
    change K.d2 x = z.val.1 at hx
    have hu : L.d₂ (L.r₂ x - z.val.2) = 0 := by
      rw [map_sub, ← L.chain₂, hx, (L.closed z).2, sub_self]
    obtain ⟨u,he⟩ := L.exact₂ _ hu
    refine ⟨(x,u),?_⟩
    change (K.d2 x, L.r₂ x - L.d₁ u) = z.val
    rw [hx, he, sub_sub_cancel]

theorem kernel :
    LinearMap.ker L.added.toH3 = LinearMap.ker (K.toH3.comp L.drop) :=
  Submodule.ext fun z => L.boundary_iff z

def forget : L.added.H3 ≃ₗ[R] K.H3 :=
  let f := L.added.toH3
  let g := K.toH3.comp L.drop
  (f.quotKerEquivOfSurjective L.added.toH3_surjective).symm.trans
    ((Submodule.quotEquivOfEq _ _ L.kernel).trans
      (g.quotKerEquivOfSurjective (K.toH3_surjective.comp L.onto)))

theorem forget_class (z : L.added.Cycles) :
    L.forget (L.added.toH3 z) = K.toH3 (L.drop z) := by
  have hz : (L.added.toH3.quotKerEquivOfSurjective L.added.toH3_surjective).symm
      (L.added.toH3 z) = (LinearMap.ker L.added.toH3).mkQ z :=
    (L.added.toH3.quotKerEquivOfSurjective L.added.toH3_surjective).symm_apply_apply
      ((LinearMap.ker L.added.toH3).mkQ z)
  unfold forget
  rw [LinearEquiv.trans_apply,hz]
  rfl

/-- Compare the two pulled back traces directly. Only one class, e.g.
the class supported at p, needs to have matching evaluations. -/
theorem on_cycles (tr : K.H3 ≃ₗ[R] R) (p : L.added.Cycles)
    (unit : tr (K.toH3 (L.drop p)) = 1)
    (a b : Y × V →ₗ[R] R)
    (ha : ∀ x, a (L.added.d2 x) = 0) (hb : ∀ x, b (L.added.d2 x) = 0)
    (hp : a p.val = b p.val) (y : L.added.Cycles) :
    a y.val = b y.val := by
  let r := tr (K.toH3 (L.drop y))
  have eq : L.added.toH3 y = L.added.toH3 (r • p) := by
    apply L.forget.injective
    apply tr.injective
    rw [L.forget_class, L.forget_class, map_smul, map_smul, map_smul,
      unit, smul_eq_mul, mul_one]
  obtain ⟨x,hx⟩ := (L.added.toH3_eq _ _).mp eq
  have e := ha x
  have f := hb x
  rw [hx, map_sub, sub_eq_zero, Submodule.coe_smul_of_tower, map_smul] at e f
  rw [e,f,hp]


theorem homotopy (tr : K.H3 ≃ₗ[R] R) (p : L.added.Cycles)
    (unit : tr (K.toH3 (L.drop p)) = 1)
    (a b : Y × V →ₗ[R] R)
    (ha : ∀ x, a (L.added.d2 x) = 0) (hb : ∀ x, b (L.added.d2 x) = 0)
    (hp : a p.val = b p.val)
    (s : Z × W →ₗ[R] Y × V)
    (split : ∀ y, L.added.d3 (s (L.added.d3 y)) = L.added.d3 y) :
    ∃ H : Z × W →ₗ[R] R, ∀ y, a y - b y = H (L.added.d3 y) :=
  (L.added.homotopic_iff s split a b).mpr (L.on_cycles tr p unit a b ha hb hp)

/-- A comparison of two traces on
the actual degree-three product. Only values on cycles are compared. -/
theorem cup_change {Y' : Type*} [AddCommGroup Y'] [Module R Y']
    (tr : K.H3 ≃ₗ[R] R) (p : L.added.Cycles)
    (unit : tr (K.toH3 (L.drop p)) = 1)
    (a : Y →ₗ[R] R) (b : Y' →ₗ[R] R) (inflate : Y × V →ₗ[R] Y')
    (ha : ∀ x, a (K.d2 x) = 0) (hb : ∀ x, b (inflate (L.added.d2 x)) = 0)
    (hp : a p.val.1 = b (inflate p.val))
    {c : Y × V} (closed : L.added.d3 c = 0)
    {left : Y} {right : Y'} (old : c.1 = left) (new : inflate c = right) :
    a left = b right := by
  rw [← old, ← new]
  exact L.on_cycles tr p unit (a.comp (LinearMap.fst _ _ _)) (b.comp inflate)
    (fun x => ha x.1) hb hp ⟨c,closed⟩

end Extra
end Selmer.Omission

#print axioms Selmer.Omission.Extra.forget_class
#print axioms Selmer.Omission.Extra.on_cycles
#print axioms Selmer.Omission.Extra.homotopy
#print axioms Selmer.Omission.Extra.cup_change


namespace Selmer.Omission
open Matrix
variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
  {I : Ideal R} {n : ℕ} {L M N P Q V W : Matrix ι ι R}

/-- The order on the *left* presentation in a span L ← M → N
passes through the backwards comparison. No order condition on M or N
and no comparison in the opposite direction are required. -/
theorem span (left : L * P = Q * M) (right : N * V = W * M)
    (p : P.map (Ideal.Quotient.mk I) = 1) (q : Q.map (Ideal.Quotient.mk I) = 1)
    (v : V.map (Ideal.Quotient.mk I) = 1) (w : W.map (Ideal.Quotient.mk I) = 1)
    (order : L.map (Ideal.Quotient.mk (I ^ n)) = 0) :
    M.map (Ideal.Quotient.mk (I ^ n)) = 0 ∧
    N.map (Ideal.Quotient.mk (I ^ (n+1))) = L.map (Ideal.Quotient.mk (I ^ (n+1))) := by
  have h := congrArg (fun X => Matrix.map X (Ideal.Quotient.mk (I ^ n))) left
  dsimp only at h
  rw [Matrix.map_mul, Matrix.map_mul, order, zero_mul] at h
  have mid : M.map (Ideal.Quotient.mk (I ^ n)) = 0 := by
    apply (Normalize.unit_mod_pow q n).mul_left_cancel
    rw [mul_zero, ← h]
  exact ⟨mid, (Normalize.leading_eq right v w mid).trans
    (Normalize.leading_eq left p q mid).symm⟩

end Selmer.Omission

#print axioms Selmer.Omission.span

