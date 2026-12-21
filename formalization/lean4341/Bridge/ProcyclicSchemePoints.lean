import Bridge.ProcyclicSchemeImage
import Bridge.ProcyclicSchemeDifference
import Bridge.Points

/-!
# Cyclotomic twist of a Weierstrass curve over the rationals

An actual proper geometrically integral group scheme has the full
zero-sum tuple group as geometric points. The identification intertwines
every allowed change of algebraically closed field and records the
inverse permutation in the Galois action.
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
open scoped Classical
open OAI.NumberTheory.RankCircuits.XL North Reef
open scoped Fin.CommRing

variable {p : Nat.Primes} {α : Additive North.GQ →+ Fin p.val}

open Selmer.SwitchRing.Frame.Arithmetic
open scoped MonObj

section Group
variable {P Q : Type*} [AddCommGroup P] [AddCommGroup Q]

def onTuples (n : ℕ) (f : P ≃+ Q) : Tuples n P ≃+ Tuples n Q where
  toFun x := ⟨fun i => f (x.val i), (map_sum f _ _).symm.trans
    ((congrArg f (show ∑ i, x.val i = 0 from x.property)).trans (map_zero _))⟩
  invFun x := ⟨fun i => f.symm (x.val i), (map_sum f.symm _ _).symm.trans
    ((congrArg f.symm (show ∑ i, x.val i = 0 from x.property)).trans (map_zero _))⟩
  left_inv x := Subtype.ext (funext fun i => f.symm_apply_apply (x.val i))
  right_inv x := Subtype.ext (funext fun i => f.apply_symm_apply (x.val i))
  map_add' x y := Subtype.ext (funext fun i => map_add f (x.val i) (y.val i))

end Group

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] {Y : Labels p α}
  {K H : Type} [Field K] [Field H] [CharZero K] [CharZero H]

def coord (K : Type) [Field K] [CharZero K] :
    fibre (Curve.model E).agp K ≃+ Pt (spread E K) :=
  Sec.pushOver.trans (Curve.points E K)

lemma coord_change (b : K →ₐ[ℚ] H) (x : fibre (Curve.model E).agp K) :
    coord E H (change _ b x) = Pt.act b.toRingHom (coord E K x) :=
  Curve.points_map E b (Sec.pushOver x)


namespace ImageModel
variable (M : ImageModel (Curve.model E).agp Y)
  [IsAlgClosed K] [IsAlgClosed H] (j : North.QB →+* K) (j' : North.QB →+* H)

def points : M.variety.Point K ≃+ Tuples p.val (Pt (spread E K)) :=
  (ontoTuples (M.embed j) (M.embed_injective j) (M.embed_sum j)
    (M.embed_of_step j)).trans (onTuples p.val (coord E K))

lemma points_apply (x : M.variety.Point K) (i : Fin p.val) :
    (points E M j x).val i = coord E K (M.embed j x i) := rfl

theorem points_natural (b : K →ₐ[ℚ] H) (g : North.GQ) (h : ∀ x, b (j x) = j' (g x))
    (x : M.variety.Point K) (i : Fin p.val) :
    (points E M j' (M.variety.map b x)).val i =
      Pt.act b.toRingHom ((points E M j x).val (i - α (.ofMul g))) := by
  rw [points_apply,points_apply,embed_natural M j j' b g h,coord_change]

end ImageModel

end ECPoints.Global.CyclotomicVariety

#print axioms ECPoints.Global.CyclotomicVariety.ImageModel.points
#print axioms ECPoints.Global.CyclotomicVariety.ImageModel.points_natural
