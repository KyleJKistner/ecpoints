import Bridge.ProcyclicPowerImage
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Image

/-!
# Restriction of a commuting endomorphism to the image

For the primitive variety formed with D^q − 1 the deck operator D
must still descend. We prove this for every endomorphism commuting
with the map factored through a closed image.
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

open ECPoints.Global.CyclotomicVariety (fibre change)
open scoped MonObj

section Lift
variable {R B : AGp (Sp ℚ)}
  (q : R ⟶ B) (i : B ⟶ R) (d : R ⟶ R)

theorem image_lift (av : B.AbVar) (sur : AlgebraicGeometry.Surjective q.alg.hom)
    (cl : IsClosedImmersion i.alg.hom) (w : q ≫ i ≫ d = (d ≫ q) ≫ i) :
    ∃ f : B ⟶ B, f ≫ i = i ≫ d := by
  have := av.toGood.integral_domain
  have := IsSchemeTheoreticallyDominant.of_isDominant q.alg.hom
  let r := (i ≫ d).alg
  let l := (d ≫ q).alg
  have sq : q.alg ≫ r = l ≫ i.alg :=
    (AGp.comp_alg q (i ≫ d)).symm.trans ((congrArg AGp.Hom.alg w).trans
      (AGp.comp_alg (d ≫ q) i))
  obtain ⟨j,hj⟩ := IsSchemeTheoreticallyDominant.exists_lift q.alg.hom r.hom l.hom i.alg.hom
    (congrArg SFT.Hom.hom sq)
  let e : B.alg ⟶ B.alg := ⟨j,by rw [← i.alg.over,← Category.assoc,hj,r.over,i.alg.over]⟩
  have hr : e ≫ i.alg = r := SFT.Hom.ext hj
  have ha : B.IsAdditive B e := AGp.IsAdditive.of_comp e i.alg
    (AGp.alg_isAdditive i) (by rw [hr]; exact AGp.alg_isAdditive (i ≫ d))
  refine ⟨B.ofAlg B e ha,AGp.alg_injective ?_⟩
  exact (AGp.comp_alg ..).trans
    ((congrArg (· ≫ i.alg) (AGp.ofAlg_alg e ha)).trans hr)

end Lift

namespace ImageModel
variable {A : AGp (Sp ℚ)} {Y : Labels N α} {s : ℕ} (M : ImageModel A Y s)
local notation "D₀" => (Restriction.shift M.res (A.cart Y.base) : CategoryTheory.End M.R)

theorem exists_rotation : ∃ f : M.B ⟶ M.B, f ≫ M.i = M.i ≫ D₀ := by
  apply image_lift M.q M.i (D₀) M.av M.onto M.closed
  rw [← Category.assoc,Category.assoc (D₀),M.factor,Preadditive.sub_comp,
    Preadditive.comp_sub,Category.id_comp,Category.comp_id]
  exact congrArg (· - (D₀)) ((pow_succ' (D₀) s).symm.trans (pow_succ (D₀) s))

def rotation : CategoryTheory.End M.B := M.exists_rotation.choose

theorem rotation_comp : M.rotation ≫ M.i = M.i ≫ D₀ := M.exists_rotation.choose_spec

end ImageModel

end ECPoints.Global.RelativeVariety

#print axioms ECPoints.Global.RelativeVariety.image_lift
#print axioms ECPoints.Global.RelativeVariety.ImageModel.rotation_comp
