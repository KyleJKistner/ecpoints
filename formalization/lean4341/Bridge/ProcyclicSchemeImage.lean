import Bridge.ProcyclicSchemeRestriction
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Representation
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Abelian
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Smooth
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.ImageAV
import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageProper
import OAI.NumberTheory.Transcendence.MixedTate.AV.Rational
import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange
import OAI.NumberTheory.ShaAV.Statement.AbVar

/-!
# The augmentation image as an abelian variety

The abelian variety B is the closed image of the deck difference D−1.
We use neither connectedness of an arbitrary kernel nor surjectivity on
rational points. A factorization on algebraically closed fields suffices.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 270000

namespace ECPoints.Global.CyclotomicVariety
open AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open OAI.AlgebraicGeometry.FunctionFieldBSD
open Function
open scoped Classical MonObj
open OAI.NumberTheory.RankCircuits.XL North Reef
open scoped Fin.CommRing

variable {p : Nat.Primes} {α : Additive North.GQ →+ Fin p.val}

variable (A : AGp (Sp ℚ)) (Y : Labels p α)

structure ImageModel where
  R : AGp (Sp ℚ)
  res : WeilRes Y.base R (A.baseChange Y.base)
  B : AGp (Sp ℚ)
  av : B.AbVar
  q : R ⟶ B
  i : B ⟶ R
  factor : q ≫ i = Restriction.shift res (A.cart Y.base) - 𝟙 R
  onto : AlgebraicGeometry.Surjective q.alg.hom
  closed : IsClosedImmersion i.alg.hom

theorem exists_image (av : A.AbVar) : Nonempty (ImageModel A Y) := by
  have ag := av.baseChange Y.base
  have := ag.projective
  have := ag.smooth
  have hq : IsQuasiProjective (A.baseChange Y.base).alg.π := IsProjective.isQuasiProjective _
  obtain ⟨R,⟨r⟩⟩ := WeilTheory.exists_res Y.base (A.baseChange Y.base) hq
  have good : R.Good := ⟨r.smooth,r.geo ag⟩
  have ab : R.AbVar := R.abVar_iff_of_field.mpr ⟨r.proper ag,good.geomIntegral⟩
  obtain ⟨B,q,i,f,h,u,_,cl⟩ := ab.image (Restriction.shift r (A.cart Y.base) - 𝟙 R)
  exact ⟨⟨R,r,B,h,q,i,f,u,cl⟩⟩

namespace ImageModel
variable {A Y} (M : ImageModel A Y)

def variety : SAV.AbVar ℚ where
  sch := M.B.over
  proper := M.av.proper
  integral := M.av.toGood.geomIntegral
  group := M.B.overGrp


variable (K : Type) [Field K] [CharZero K]

def sections : M.variety.Point K ≃+ fibre M.B K :=
  Sec.pushOver.symm

variable {K} {H : Type} [Field H] [CharZero H]

lemma sections_map (b : K →ₐ[ℚ] H) (x : M.variety.Point K) :
    M.sections H (M.variety.map b x) = change M.B b (M.sections K x) := by
  exact Sec.ext rfl

theorem injective : Injective (Sec.map M.i (s := Sp.map (algebraMap ℚ K))) := by
  have := M.closed
  intro x y h
  exact Sec.ext ((cancel_mono M.i.alg.hom).mp (congrArg Sec.hom h))

theorem surjective [IsAlgClosed K] :
    Function.Surjective (Sec.map M.q (s := Sp.map (algebraMap ℚ K))) := by
  have := M.onto
  intro y
  let s := Sp.pt (algebraMap ℚ K)
  obtain ⟨x,hx⟩ := M.q.ac_surjective s (Sec.toPt (q := s) y)
  refine ⟨Sec.ofPt x,?_⟩
  exact (WeilRes.ofPt_map M.q x).symm.trans ((congrArg Sec.ofPt hx).trans
    (Sec.ofPt.apply_symm_apply _))

abbrev perm := Restriction.coordinates M.res (A.cart Y.base) (K := K)

variable (j : North.QB →+* K)

def embed : M.variety.Point K →+ (Fin p.val → fibre A K) :=
  (M.perm j).toAddMonoidHom.comp ((Sec.map M.i).comp (M.sections K).toAddMonoidHom)

lemma embed_injective : Injective (M.embed j) :=
  (M.perm j).injective.comp (M.injective.comp (M.sections K).injective)

lemma embed_natural (j' : North.QB →+* H) (b : K →ₐ[ℚ] H) (g : North.GQ)
    (h : ∀ x, b (j x) = j' (g x)) (x : M.variety.Point K) (a : Fin p.val) :
    M.embed j' (M.variety.map b x) a =
      change A b (M.embed j x (a - α (.ofMul g))) := by
  change M.perm j' (Sec.map M.i (M.sections H (M.variety.map b x))) a = _
  rw [sections_map]
  have sq (z : fibre M.B K) :
      Sec.map M.i (change M.B b z) = change M.R b (Sec.map M.i z) :=
    Sec.ext (Category.assoc ..)
  rw [sq]
  exact Restriction.coordinates_natural M.res (A.cart Y.base) j j' b g h _ a

lemma embed_q (x : fibre M.R K) (a : Fin p.val) :
    M.embed j ((M.sections K).symm (Sec.map M.q x)) a =
      M.perm j x (a+1) - M.perm j x a := by
  change M.perm j (Sec.map M.i (M.sections K ((M.sections K).symm (Sec.map M.q x)))) a = _
  rw [AddEquiv.apply_symm_apply,← Sec.map_comp,M.factor]
  have sub (D : M.R ⟶ M.R) : Sec.map (D - 𝟙 M.R) x = Sec.map D x - x := by
    have h := Sec.map_addHom (D - 𝟙 M.R) (𝟙 M.R) x
    rw [sub_add_cancel,Sec.map_id] at h
    exact eq_sub_iff_add_eq.mpr h.symm
  rw [sub,map_sub,Pi.sub_apply]
  exact congrArg (· - M.perm j x a)
    (Restriction.coordinates_shift M.res (A.cart Y.base) j x a)


section AlgebraicallyClosed
variable [IsAlgClosed K]

lemma embed_sum (x : M.variety.Point K) : ∑ a, M.embed j x a = 0 := by
  obtain ⟨y,hy⟩ := M.surjective (M.sections K x)
  obtain rfl : (M.sections K).symm (Sec.map M.q y) = x :=
    (M.sections K).symm_apply_eq.mpr hy
  simp only [M.embed_q,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight 1) (M.perm j y))

omit [IsAlgClosed K] in
lemma embed_of_step (x : Fin p.val → fibre A K) :
    ∃ y : M.variety.Point K, ∀ i, M.embed j y i = x (i+1) - x i := by
  obtain ⟨y,rfl⟩ := (M.perm j).surjective x
  exact ⟨_,M.embed_q j y⟩

end AlgebraicallyClosed
end ImageModel
end ECPoints.Global.CyclotomicVariety

#print axioms ECPoints.Global.CyclotomicVariety.exists_image
#print axioms ECPoints.Global.CyclotomicVariety.ImageModel.variety
#print axioms ECPoints.Global.CyclotomicVariety.ImageModel.embed_natural
#print axioms ECPoints.Global.CyclotomicVariety.ImageModel.embed_sum
