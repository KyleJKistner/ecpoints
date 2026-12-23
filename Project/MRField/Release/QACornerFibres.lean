import MRField.Release.QACornerSilent

/-!
# Invariance of both terms of the corrected cochain

The derivative need not be crossed. It and the formal upper evaluation
are controlled by the *same* finite proper-vertex tests. Everything on
the right is dealt with by its crossed law, including inside a cup.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace QACorner
open Finset MRChecks.Cochains MRChecks.Expansion

theorem crossed_right {G M : Type} [Group G] [AddCommGroup M]
    [DistribMulAction G M] {f : G → M} (hf : Crossed f)
    {g u : G} (h : f (g⁻¹*u) = 0) : f u = f g := by
  have e := hf g (g⁻¹*u)
  rwa [mul_inv_cancel_left,h,smul_zero,add_zero] at e

theorem crossed_term {G M : Type} [Group G] [AddCommGroup M]
    [DistribMulAction G M] {f : G → M} (hf : Crossed f)
    {g t u v : G} (h : f (g⁻¹*u) = 0) (k : f ((g*t)⁻¹*(u*v)) = 0) :
    u • f v = g • f t := by
  have a := crossed_right hf k
  rw [hf,hf,crossed_right hf h] at a
  exact add_left_cancel a

variable {ι R G U U' V W T T' : Type} [DecidableEq ι] [CommRing R] [Group G]
    [AddCommGroup U] [Module R U] [AddCommGroup U'] [Module R U']
    {π : R} {z : ι} {J : Finset ι} {p : ℕ}
    {F : Facets π z J G U} {F' : Facets π z J G U'} {s : R →+* ZMod p}
    [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]
    [AddCommGroup T] [DistribMulAction G T] (X : Levels F s V T)
    [AddCommGroup W] [Module (ZMod p) W] [DistribMulAction G W]
    [AddCommGroup T'] [DistribMulAction G T'] (Y : Levels F' s W T')
    (B : V →+ W →+ ZMod p)
variable [DistribMulAction G (ZMod p)] {b : G → ZMod p}
    {x : G → U} {y : G → U'}

namespace Levels

/-- Tests solely on inertia elements, at the two given precisions. -/
structure Inactive (x : G → U) (y : G → U') (b : G → ZMod p) (u : G) : Prop where
  formal : F.Silent u
  left : X.high x u = 0
  right : Y.high y u = 0
  old : Y.oldVector u = 0
  primitive : b u = 0
  slope : F.digit s u z = 0
  scalar : ∀ a : ZMod p, u • a = a

theorem value_right (hb : ∀ g t, d1 b g t = X.product Y B J g t)
    {t v : G} (old : Y.oldVector (t⁻¹*v) = 0) (zero : b (t⁻¹*v) = 0) :
    b v = b t := by
  let ax := X.oldAction
  let ay := Y.oldAction
  have h := hb t (t⁻¹*v)
  change d1 b t (t⁻¹*v) =
    entry X.box Y.box B J (X.oldVector t) (t • Y.oldVector (t⁻¹*v)) at h
  rw [d1,zero,old,smul_zero,smul_zero,map_zero,mul_inv_cancel_left,
    zero_sub,neg_add_eq_sub] at h
  exact (sub_eq_zero.mp h).symm

theorem invariant (hx : Crossed (X.high x)) (hy : Crossed (Y.high y))
    (hb : ∀ g t, d1 b g t = X.product Y B J g t)
    {g t u v : G} (a : X.Inactive Y x y b (g⁻¹*u)) (c : X.Inactive Y x y b (t⁻¹*v))
    (d : X.Inactive Y x y b ((g*t)⁻¹*(u*v))) :
    X.delta x u = X.delta x g ∧ u • Y.high y v = g • Y.high y t ∧
      X.secondary Y B b u v = X.secondary Y B b g t := by
  let ax := X.oldAction
  let ay := Y.oldAction
  obtain ⟨e,r⟩ := X.right_formal a.formal
  have m : X.derivative Y B u v = X.derivative Y B g t := by
    have cy : Crossed Y.oldVector := crossed Y.box
    change entry X.box Y.box B J (X.derivativeVector u) (u • Y.oldVector v) =
      entry X.box Y.box B J (X.derivativeVector g) (g • Y.oldVector t)
    rw [r,crossed_term cy a.old d.old]
  have q : F.digit s u z = F.digit s g z := by
    have j := congrFun (F.add X.zero g (g⁻¹*u)) z
    rwa [mul_inv_cancel_left,Pi.add_apply,a.slope,add_zero] at j
  have scal : u • b t = g • b t := by
    have j := congrArg (fun x => g • x) (a.scalar (b t))
    rwa [← mul_smul,mul_inv_cancel_left] at j
  refine ⟨congrArg₂ (· - ·) e (crossed_right hx a.left),crossed_term hy a.right d.right,?_⟩
  rw [secondary,secondary,m,q,X.value_right Y B hb c.old c.primitive,scal]

end Levels
end QACorner
#print axioms QACorner.crossed_term
#print axioms QACorner.Levels.value_right
#print axioms QACorner.Levels.invariant
