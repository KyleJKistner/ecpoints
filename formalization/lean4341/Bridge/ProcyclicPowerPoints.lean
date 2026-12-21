import Bridge.ProcyclicPowerImage
import Bridge.ProcyclicPowerDifference
import Bridge.ProcyclicSchemePoints

/-!
# Primitive coordinates and their naturality

For N = q p these are exactly the primitive lattice coordinates,
with zero trace on every fibre. The geometric identification uses
the same labels over the global and local algebraic closures.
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

open ECPoints.Global.CyclotomicVariety (coord coord_change)

variable {p q : ℕ} [NeZero p] [NeZero q] (h : N = q*p)
  {Y : Labels N α} {K H : Type} [Field K] [Field H] [CharZero K] [CharZero H]
  [IsAlgClosed K] [IsAlgClosed H]

namespace ImageModel
section General
variable {A : AGp (Sp ℚ)} (M : ImageModel A Y q) (j : North.QB →+* K)

lemma embed_mem (x : M.variety.Point K) :
    M.embed j x ∈ normZero (kernel h) (fibre A K) := by
  obtain ⟨y,hy⟩ := M.surjective (M.sections K x)
  obtain rfl : (M.sections K).symm (Sec.map M.q y) = x :=
    (M.sections K).symm_apply_eq.mpr hy
  rw [show M.embed j ((M.sections K).symm (Sec.map M.q y)) = _ from funext (M.embed_q j y)]
  exact step_mem h (M.perm j y)

def raw : M.variety.Point K ≃+ Tuples (kernel h) (fibre A K) :=
  AddEquiv.ofBijective ((M.embed j).codRestrict (normZero (kernel h) _) (M.embed_mem h j)) (by
    constructor
    · intro x y e
      exact M.embed_injective j (congrArg Subtype.val e)
    · intro x
      obtain ⟨z,hz⟩ := step_full h x
      obtain ⟨b,hb⟩ := M.embed_of_step j z
      exact ⟨b,Subtype.ext (funext fun a => (hb a).trans (hz a))⟩)

end General

def congr {P Q : Type} [AddCommGroup P] [AddCommGroup Q] (e : P ≃+ Q) :
    Tuples (kernel h) P ≃+ Tuples (kernel h) Q where
  toFun := toTuple (kernel h) e.toAddMonoidHom
  invFun := toTuple (kernel h) e.symm.toAddMonoidHom
  left_inv x := Subtype.ext (funext fun i => e.symm_apply_apply (x.val i))
  right_inv x := Subtype.ext (funext fun i => e.apply_symm_apply (x.val i))
  map_add' := map_add _

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]
  (M : ImageModel (Curve.model E).agp Y q)
  (j : North.QB →+* K) (j' : North.QB →+* H)

def points : M.variety.Point K ≃+ Tuples (kernel h) (Pt (spread E K)) :=
  (M.raw h j).trans (congr h (coord E K))

lemma points_apply (x : M.variety.Point K) (i : Fin N) :
    (M.points h E j x).val i = coord E K (M.embed j x i) := rfl

theorem points_natural (b : K →ₐ[ℚ] H) (g : North.GQ) (he : ∀ x, b (j x) = j' (g x))
    (x : M.variety.Point K) (i : Fin N) :
    (M.points h E j' (M.variety.map b x)).val i =
      Pt.act b.toRingHom ((M.points h E j x).val (i - α (.ofMul g))) := by
  rw [points_apply,points_apply,embed_natural M j j' b g he,coord_change]

end ImageModel

end ECPoints.Global.RelativeVariety

#print axioms ECPoints.Global.RelativeVariety.ImageModel.raw
#print axioms ECPoints.Global.RelativeVariety.ImageModel.points
#print axioms ECPoints.Global.RelativeVariety.ImageModel.points_natural
