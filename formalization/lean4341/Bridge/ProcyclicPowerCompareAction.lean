import Bridge.ProcyclicPowerCompareSel

/-!
# Equivariance and duality for a geometric comparison

A commutation identity on geometric points implies the corresponding
identity of scheme morphisms by geometric reducedness and properness.
Consequently the induced maps on Selmer groups carry the same symmetry.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000

namespace ECPoints.Global.CyclotomicVariety.Push
open CategoryTheory AlgebraicGeometry SAV
open scoped MonObj

variable {k : Type} [Field k] (A B : AbVar k)
  (f : A.sch ⟶ B.sch) [IsMonHom f]

lemma eq_of_point (g : A.sch ⟶ B.sch) [IsMonHom g]
    (h : ∀ x, point A B f (AlgebraicClosure k) x = point A B g (AlgebraicClosure k) x) : f = g := by
  have := GeometricallyIntegral.isIntegral_of_subsingleton A.sch.hom
  apply Over.OverMorphism.ext
  refine Scheme.Hom.ext_geom B.sch.hom ((Over.w f).trans (Over.w g).symm)
    A.sch.hom (Sp.pt (algebraMap k (AlgebraicClosure k))) ?_
  intro p
  apply Scheme.pt.ext
  exact congrArg (fun t : B.Point (AlgebraicClosure k) => (Additive.toMul t).left)
    (h (asPoint A p.val.hom (congrArg Scheme.pt.hom p.property)))

variable (r : A.sch ⟶ A.sch) [IsMonHom r] (s : B.sch ⟶ B.sch) [IsMonHom s]
  (hc : ∀ x : A.Point (AlgebraicClosure k), point A B f (AlgebraicClosure k) (point A A r (AlgebraicClosure k) x) = point B B s (AlgebraicClosure k) (point A B f (AlgebraicClosure k) x))

include hc in
theorem comm_of_point : r ≫ f = f ≫ s := by
  apply eq_of_point A B
  intro x
  change Additive.ofMul (Additive.toMul x ≫ (r ≫ f)) =
    Additive.ofMul (Additive.toMul x ≫ (f ≫ s))
  rw [← Category.assoc,← Category.assoc]
  exact hc x


variable (K : Type) [Field K] [Algebra k K] [NumberField K] (p : ℕ)

include hc in
theorem limit_comm (x : A.SelInf K p) :
    limit A B f K p (limit A A r K p x) = limit B B s K p (limit A B f K p x) := by
  rw [← limit_comp,← limit_comp,limit_congr A B _ K p _ (comm_of_point A B f r s hc)]

variable (hb : Function.Bijective (point A B f (AlgebraicClosure k)))

include hc in
theorem selEquiv_symm_comm (y : B.SelInf K p) :
    (selEquiv A B f hb K p).symm (limit B B s K p y) =
    limit A A r K p ((selEquiv A B f hb K p).symm y) := by
  apply (selEquiv A B f hb K p).injective
  rw [AddEquiv.apply_symm_apply]
  exact (congrArg (limit B B s K p)
    ((selEquiv A B f hb K p).apply_symm_apply y)).symm.trans
    (limit_comm A B f r s hc K p _).symm

variable (T : Type) [AddCommGroup T]

def dualEquiv :
    (A.SelInf K p →+ T) ≃+ (B.SelInf K p →+ T) where
  toFun v := v.comp (selEquiv A B f hb K p).symm.toAddMonoidHom
  invFun w := w.comp (selEquiv A B f hb K p).toAddMonoidHom
  left_inv v := DFunLike.ext _ _ fun x =>
    congrArg v ((selEquiv A B f hb K p).symm_apply_apply x)
  right_inv w := DFunLike.ext _ _ fun y =>
    congrArg w ((selEquiv A B f hb K p).apply_symm_apply y)
  map_add' _ _ := rfl

end ECPoints.Global.CyclotomicVariety.Push

#print axioms ECPoints.Global.CyclotomicVariety.Push.comm_of_point
#print axioms ECPoints.Global.CyclotomicVariety.Push.selEquiv_symm_comm
#print axioms ECPoints.Global.CyclotomicVariety.Push.dualEquiv
