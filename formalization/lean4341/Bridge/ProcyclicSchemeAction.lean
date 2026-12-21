import Bridge.ProcyclicSchemeRotate
import Bridge.ProcyclicSchemePush

/-!
# Geometric endomorphism action on the Selmer limit

The action is induced by postcomposition on actual division points.
Both the period and the cyclotomic relation transfer from group schemes,
over any number field and at every prime.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 980000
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

open scoped MonObj

namespace ImageModel
variable {A : AGp (Sp ℚ)} {Y : Labels p α} (M : ImageModel A Y)
variable (K : Type) [Field K] [Algebra ℚ K] [NumberField K]


local instance monoidMap (f : M.B ⟶ M.B) :
    IsMonHom (show M.variety.sch ⟶ M.variety.sch from f.asOver) :=
  show IsMonHom f.asOver from inferInstance

variable (ℓ : ℕ)
local notation "V₀" => M.variety
local notation "S₀" => SAV.AbVar.SelInf (V₀) K ℓ

def action : CategoryTheory.End M.B →+* AddMonoid.End (S₀) :=
  RingHom.mk' {
    toFun := fun f => Push.limit (V₀) (V₀) f.asOver K ℓ
    map_one' := by
      change Push.limit (V₀) (V₀) (𝟙 M.B : M.B ⟶ M.B).asOver K ℓ = _
      refine (Push.limit_congr (V₀) (V₀) _ K ℓ (𝟙 _) (AGp.asOver_id (G := M.B))).trans ?_
      exact AddMonoidHom.ext (Push.limit_id (V₀) K ℓ)
    map_mul' := by
      intro f g
      have : IsMonHom (show (V₀).sch ⟶ (V₀).sch from g.asOver ≫ f.asOver) :=
        show IsMonHom (g.asOver ≫ f.asOver) from inferInstance
      change Push.limit (V₀) (V₀) (g ≫ f).asOver K ℓ = _
      refine (Push.limit_congr (V₀) (V₀) _ K ℓ (g.asOver ≫ f.asOver)
        (AGp.asOver_comp g f)).trans ?_
      exact AddMonoidHom.ext (Push.limit_comp (V₀) (V₀) g.asOver K ℓ (V₀) f.asOver) }
    (by
      intro f g
      exact AddMonoidHom.ext (Push.limit_mul (V₀) (V₀) f.asOver K ℓ g.asOver
        (f+g : M.B ⟶ M.B).asOver (AGp.asOver_add f g)))

theorem action_eq (f : CategoryTheory.End M.B) :
    M.action K ℓ f = Push.limit (V₀) (V₀) f.asOver K ℓ := rfl

def selRotation : (S₀) ≃+ (S₀) :=
  letI := M.deck_hom
  letI := M.deck_inv
  Push.limitEquiv (V₀) (V₀) K ℓ M.deckIso

theorem selRotation_apply (x : S₀) :
    M.selRotation K ℓ x = M.action K ℓ M.rotation x := rfl

theorem action_pow : M.action K ℓ M.rotation ^ p.val = 1 := by
  rw [← map_pow,M.rotation_pow,map_one]

theorem action_norm : (∑ i : Fin p.val, M.action K ℓ M.rotation ^ i.val) = 0 := by
  simp only [← map_pow,← map_sum,M.rotation_norm,map_zero]

end ImageModel

end ECPoints.Global.CyclotomicVariety

#print axioms ECPoints.Global.CyclotomicVariety.ImageModel.action
#print axioms ECPoints.Global.CyclotomicVariety.ImageModel.selRotation
#print axioms ECPoints.Global.CyclotomicVariety.ImageModel.action_pow
#print axioms ECPoints.Global.CyclotomicVariety.ImageModel.action_norm
