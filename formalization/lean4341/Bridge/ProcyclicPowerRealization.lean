import Bridge.ProcyclicPowerIndependent
import Bridge.ProcyclicPowerCompareIso

/-!
# Realizing the prescribed geometric identification by a morphism

Over ℚ the realizing morphism is automatically a group scheme
isomorphism. Conjugation supplies the inverse rotation for the
comparison, so the only extra action hypothesis is the value of the
distinguished root on the dual.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7100
set_option synthInstance.maxHeartbeats 220000

namespace ECPoints.Global.RelativeVariety
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve CategoryTheory
open Selmer Selmer.Primitive Selmer.Bar Selmer.FibreSubgroup KummerPreimage
open ECPoints.Global.CyclotomicVariety
open scoped MonObj Fin.CommRing Classical

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {k : ℕ}
  {α : Additive GQ →+ Fin (p.val ^ (k+1))}
local notation "Qb" => AlgebraicClosure ℚ
local notation "Z₀" => ZMod (p.val ^ (k+1))
local notation "T" => SAV.Selmer.QpZp p.val

structure Realization (D : Model E p k α) (X : SAV.AbVar ℚ)
    (H : AddSubgroup ((Z₀) → (variety E).Point Qb))
    (e : X.Point Qb ≃+ H) where
  trace : ∀ x, x ∈ H ↔ Residues.traceCondition p k E x
  map : X.sch ⟶ D.variety.sch
  [group : IsMonHom map]
  agrees : ∀ x, Residues.geom D H trace (Push.point X D.variety map Qb x) = e x

attribute [instance] Realization.group

namespace Realization
variable {D : Model E p k α} {X : SAV.AbVar ℚ}
  {H : AddSubgroup (ZMod (p.val ^ (k+1)) → (variety E).Point (AlgebraicClosure ℚ))}
  {e : X.Point (AlgebraicClosure ℚ) ≃+ H} (c : Realization D X H e)
local notation "A₀" => D.variety
local notation "S₀" => X.SelInf ℚ p.val
local notation "S₁" => SAV.AbVar.SelInf (A₀) ℚ p.val

theorem bijective : Function.Bijective (Push.point X D.variety c.map Qb) := by
  have h : ⇑(Push.point X D.variety c.map Qb) =
      ⇑(e.trans (Residues.geom D H c.trace).symm) := by
    funext x
    apply (Residues.geom D H c.trace).injective
    rw [c.agrees,AddEquiv.trans_apply,AddEquiv.apply_symm_apply]
  rw [h]
  exact AddEquiv.bijective _

theorem map_unique (d : Realization D X H e) : c.map = d.map := by
  apply Push.eq_of_point
  intro x
  apply (Residues.geom D H c.trace).injective
  rw [c.agrees,d.agrees]


def iso : X.sch ≅ D.variety.sch :=
  Push.asIsoOfPoint X D.variety c.map c.bijective

instance iso_group : IsMonHom c.iso.hom := c.group

def deck : X.sch ≅ X.sch :=
  c.iso ≪≫ D.deck ≪≫ c.iso.symm

instance deck_group : IsMonHom c.deck.hom := by
  change IsMonHom (c.iso.hom ≫ D.deck.hom ≫ c.iso.inv)
  infer_instance

theorem forward : c.deck.hom ≫ c.map = c.map ≫ D.deck.hom := by
  change (c.iso.hom ≫ D.deck.hom ≫ c.iso.inv) ≫ c.iso.hom = c.iso.hom ≫ D.deck.hom
  rw [Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]

theorem backward : c.deck.inv ≫ c.map = c.map ≫ D.deck.inv := by
  change ((c.iso.hom ≫ D.deck.inv) ≫ c.iso.inv) ≫ c.iso.hom = c.iso.hom ≫ D.deck.inv
  rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]

theorem inverse_label (x : X.Point Qb) (i : Z₀) :
    (e (Push.point X X c.deck.inv Qb x)).val i = (e x).val (i-1) := by
  have h : Push.point X D.variety c.map Qb (Push.point X X c.deck.inv Qb x) =
      (Residues.turn D).symm (Push.point X D.variety c.map Qb x) :=
    congrArg Additive.ofMul ((Category.assoc _ _ _).trans
      ((congrArg (Additive.toMul x ≫ ·) c.backward).trans (Category.assoc _ _ _).symm))
  rw [← c.agrees,← c.agrees x,h,Residues.geom_inverse]


theorem forward_label (x : X.Point Qb) (i : Z₀) :
    (e (Push.point X X c.deck.hom Qb x)).val i = (e x).val (i+1) := by
  have h : Push.point X D.variety c.map Qb (Push.point X X c.deck.hom Qb x) =
      Residues.turn D (Push.point X D.variety c.map Qb x) :=
    congrArg Additive.ofMul ((Category.assoc _ _ _).trans
      ((congrArg (Additive.toMul x ≫ ·) c.forward).trans (Category.assoc _ _ _).symm))
  rw [← c.agrees,← c.agrees x,h,Residues.geom_rotation]

def comparison : Comparison D X H e where
  trace := c.trace
  map := c.map
  agrees := c.agrees
  back := c.deck.inv
  inverse := c.inverse_label

def selmerEquiv : (S₀) ≃+ (S₁) := c.comparison.selmerEquiv

variable (K : Coef.Model p.val (p.val ^ (k+1))) (odd : 3 ≤ p.val)

def Compatible (L : Module K.A ((S₀) →+ T)) : Prop :=
  letI := L
  ∀ (v : (S₀) →+ T) (x : S₀), (K.C.u • v) x = v (Push.limit X X c.deck.inv ℚ p.val x)

def dualLinear (odd : 3 ≤ p.val) (L : Module K.A ((S₀) →+ T)) (hc : c.Compatible K L) :
    letI := L
    letI := D.dualModule K odd
    ((S₀) →+ T) ≃ₗ[K.A] ((S₁) →+ T) :=
  c.comparison.dualLinear K odd L hc


@[instance_reducible] def canonical (odd : 3 ≤ p.val) : Module K.A ((S₀) →+ T) :=
  letI := D.dualModule K odd
  c.comparison.dual.module K.A

theorem canonical_root : c.Compatible K (c.canonical K odd) := by
  let := D.dualModule K odd
  let := c.canonical K odd
  intro v x
  obtain ⟨y,rfl⟩ := c.comparison.selmerEquiv.symm.surjective x
  change c.comparison.dual (K.C.u • v) y =
    v (Push.limit X X c.comparison.back ℚ p.val (c.comparison.selmerEquiv.symm y))
  have h : c.comparison.dual (K.C.u • v) = K.C.u • c.comparison.dual v :=
    (c.comparison.dual.linearEquiv K.A).map_smul _ _
  rw [h,D.dual_root K odd,c.comparison.dual_apply,c.comparison.selmer_symm]

theorem unique (L : Module K.A ((S₀) →+ T)) (hc : c.Compatible K L) :
    L = c.canonical K odd := by
  let := D.dualModule K odd
  let := L
  apply Module.ext
  refine funext fun a => funext fun v => c.comparison.dual.injective ?_
  exact ((c.dualLinear K odd L hc).map_smul a v).trans
    ((c.comparison.dual.linearEquiv K.A).map_smul a v).symm

end Realization

end ECPoints.Global.RelativeVariety

#print axioms ECPoints.Global.RelativeVariety.Realization.map_unique
#print axioms ECPoints.Global.RelativeVariety.Realization.iso
#print axioms ECPoints.Global.RelativeVariety.Realization.forward_label
#print axioms ECPoints.Global.RelativeVariety.Realization.inverse_label
#print axioms ECPoints.Global.RelativeVariety.Realization.dualLinear
#print axioms ECPoints.Global.RelativeVariety.Realization.canonical_root
#print axioms ECPoints.Global.RelativeVariety.Realization.unique
