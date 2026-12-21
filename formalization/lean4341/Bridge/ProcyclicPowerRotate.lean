import Bridge.ProcyclicPowerLift
import Bridge.ProcyclicPowerPoints
import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom

/-!
# Geometric rotation on the primitive model

The descended operator D has period N. Summing over the subgroup of
order p gives zero as an equality of group scheme endomorphisms.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 270000

namespace ECPoints.Global.RelativeVariety
open AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open OAI.AlgebraicGeometry.FunctionFieldBSD
open Function
open scoped Classical
open OAI.NumberTheory.RankCircuits.XL North Reef
open scoped Fin.CommRing

variable {N : ℕ} [NeZero N] {α : Additive North.GQ →+ Fin N}

open RelativeTwist
open ECPoints.Global.CyclotomicVariety (fibre change)
open scoped MonObj

namespace ImageModel
variable {A : AGp (Sp ℚ)} {Y : Labels N α} {s : ℕ} (M : ImageModel A Y s)
variable {K : Type} [Field K] [CharZero K]

lemma embed_shift (j : North.QB →+* K) (x : fibre M.B K) (a : Fin N) :
    M.perm j (Sec.map M.i (Sec.map M.rotation x)) a = M.perm j (Sec.map M.i x) (a+1) := by
  rw [← Sec.map_comp,M.rotation_comp,Sec.map_comp]
  exact Restriction.coordinates_shift M.res (A.cart Y.base) j (Sec.map M.i x) a

lemma ext_sections {f g : M.B ⟶ M.B} (h : ∀ x : fibre M.B North.QB, Sec.map f x = Sec.map g x) :
    f = g := by
  have := M.av.toGood.integral_domain
  apply AGp.alg_injective
  apply SFT.Hom.ext_geom (Sp.pt (algebraMap ℚ North.QB))
  intro x
  exact Subtype.ext (Scheme.pt.ext (congrArg Sec.hom (h (Sec.ofPt x))))

def onPoints (K : Type) [Field K] [CharZero K] :
    M.variety.Point K →+ M.variety.Point K :=
  (M.sections K).symm.toAddMonoidHom.comp ((Sec.map M.rotation).comp (M.sections K).toAddMonoidHom)

lemma onPoints_def (x : M.variety.Point K) :
    M.onPoints K x = Additive.ofMul (Additive.toMul x ≫ M.rotation.asOver) :=
  congrArg Additive.ofMul (Over.OverMorphism.ext rfl)

lemma embed_onPoints (j : North.QB →+* K) (x : M.variety.Point K) (a : Fin N) :
    M.embed j (M.onPoints K x) a = M.embed j x (a+1) := by
  change M.perm j (Sec.map M.i (M.sections K
    ((M.sections K).symm (Sec.map _ (M.sections K x))))) a = _
  rw [AddEquiv.apply_symm_apply]
  exact M.embed_shift j (M.sections K x) a


lemma embed_shift_pow (j : North.QB →+* K) (x : fibre M.B K) (a : Fin N) (n : ℕ) :
    M.perm j (Sec.map M.i (Sec.map (M.rotation ^ n) x)) a =
      M.perm j (Sec.map M.i x) (a + n) := by
  induction n generalizing a with
  | zero =>
    rw [pow_zero,CategoryTheory.End.one_def,Sec.map_id,Nat.cast_zero,add_zero]
  | succ n ih =>
    rw [pow_succ',CategoryTheory.End.mul_def,Sec.map_comp,M.embed_shift,ih,
      Nat.cast_succ,add_assoc,add_comm 1]

theorem rotation_pow : M.rotation ^ N = 1 := by
  apply M.ext_sections
  intro x
  apply M.injective
  let j : North.QB →+* North.QB := RingHom.id _
  apply (M.perm j).injective
  funext a
  rw [M.embed_shift_pow,CategoryTheory.End.one_def,Sec.map_id,Fin.natCast_self,add_zero]

def eval_sum (j : North.QB →+* K) (x : fibre M.B K) (a : Fin N) :
    (M.B ⟶ M.B) →+ fibre A K :=
  AddMonoidHom.mk' (fun f => M.perm j (Sec.map M.i (Sec.map f x)) a) (by
    intro f g
    rw [Sec.map_addHom,map_add,map_add,Pi.add_apply])

theorem rotation_norm {p : ℕ} [NeZero p] [NeZero s] (h : N = s*p) :
    (∑ k : Fin p, M.rotation ^ (s*k.val)) = 0 := by
  apply M.ext_sections
  intro x
  apply M.injective
  let j : North.QB →+* North.QB := RingHom.id _
  apply (M.perm j).injective
  funext a
  change M.eval_sum j x a (∑ k : Fin p, M.rotation ^ (s*k.val)) = M.eval_sum j x a 0
  rw [map_sum,map_zero]
  have eq (k : Fin p) :
      M.eval_sum j x a (M.rotation ^ (s*k.val)) =
        M.perm j (Sec.map M.i x) (a+(kernelIndex h k).val) := by
    change M.perm j (Sec.map M.i (Sec.map (M.rotation ^ (s*k.val)) x)) a = _
    rw [M.embed_shift_pow,kernel_val]
  simp only [eq]
  refine (Equiv.sum_comp (kernelIndex h)
    (fun b : kernel h => M.perm j (Sec.map M.i x) (a+b.val))).trans ?_
  have H := M.embed_mem h j ((M.sections North.QB).symm x) a
  have e : M.embed j ((M.sections North.QB).symm x) = M.perm j (Sec.map M.i x) := by
    change M.perm j (Sec.map M.i (M.sections _ _)) = _
    rw [AddEquiv.apply_symm_apply]
  rw [e] at H
  exact H

def rotationIso : M.B ≅ M.B where
  hom := M.rotation
  inv := M.rotation ^ (N - 1)
  hom_inv_id := by
    rw [← CategoryTheory.End.mul_def,← pow_succ,
        Nat.sub_add_cancel (show 1 ≤ N from NeZero.one_le),M.rotation_pow,CategoryTheory.End.one_def]
  inv_hom_id := by
    rw [← CategoryTheory.End.mul_def,← pow_succ',
        Nat.sub_add_cancel (show 1 ≤ N from NeZero.one_le),M.rotation_pow,CategoryTheory.End.one_def]

def deckIso : M.variety.sch ≅ M.variety.sch where
  hom := M.rotation.asOver
  inv := M.rotationIso.inv.asOver
  hom_inv_id := by
    change M.rotationIso.hom.asOver ≫ M.rotationIso.inv.asOver = 𝟙 M.B.over
    rw [← AGp.asOver_comp,Iso.hom_inv_id,AGp.asOver_id]
  inv_hom_id := by
    change M.rotationIso.inv.asOver ≫ M.rotationIso.hom.asOver = 𝟙 M.B.over
    rw [← AGp.asOver_comp,Iso.inv_hom_id,AGp.asOver_id]

theorem deck_hom : IsMonHom M.deckIso.hom :=
  show IsMonHom M.rotation.asOver from inferInstance

theorem deck_inv : IsMonHom M.deckIso.inv :=
  show IsMonHom M.rotationIso.inv.asOver from inferInstance

theorem deck_point (x : M.variety.Point K) :
    M.onPoints K x = Additive.ofMul (Additive.toMul x ≫ M.deckIso.hom) := M.onPoints_def x

end ImageModel

end ECPoints.Global.RelativeVariety

#print axioms ECPoints.Global.RelativeVariety.ImageModel.rotation_comp
#print axioms ECPoints.Global.RelativeVariety.ImageModel.rotation_pow
#print axioms ECPoints.Global.RelativeVariety.ImageModel.rotation_norm
#print axioms ECPoints.Global.RelativeVariety.ImageModel.deckIso
#print axioms ECPoints.Global.RelativeVariety.ImageModel.deck_hom
#print axioms ECPoints.Global.RelativeVariety.ImageModel.deck_inv
#print axioms ECPoints.Global.RelativeVariety.ImageModel.deck_point
