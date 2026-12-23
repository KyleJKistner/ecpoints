-- Yao Xu, Apache-2.0. Imports relocated from Bridge to MRField.Release.MRGeometry.Xu.
import MRField.Release.MRGeometry.Xu.DivisionReduction
import MRField.Release.MRGeometry.Xu.DivisionGalois
import OAI.NumberTheory.Transcendence.Deep.ATower.Base

/-! # The integral étale comparison with the Tate dual -/

open CategoryTheory AlgebraicGeometry Module
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Deep
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Abelian.Schemes
open OAI.AlgebraicGeometry.AbelianScheme.TateComparison

namespace MumfordTateAbelian.DivisionTorsor

noncomputable section

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
variable {g : ℕ} (A : AbelianScheme g (Sp k)) (q : ℕ) [Fact q.Prime]
variable (s : k →+* ℂ) [ArtinKit]

local instance adicDivisionLevelNeZero (n : ℕ) : NeZero (q ^ n) :=
  ⟨pow_ne_zero _ (Fact.out : q.Prime).ne_zero⟩

private abbrev tate := Add.schemeTateModule A.scheme (Over.mk (𝟙 (Sp k))) q
private abbrev cohom := Et.cohomZ A.scheme.left q 1

private def limitOfAdjacent (T : ATower q) (f : ∀ n : ℕ, T n)
    (h : ∀ m : ℕ, T.map (Nat.le_succ m) (f (m + 1)) = f m) : T.Lim where
  val := f
  compat := by
    intro m n e
    induction e with
    | refl => exact T.map_self _
    | @step n e ih => rw [← T.map_map e (Nat.le_succ n), h n, ih]

private lemma inverseCharacter_reduction (x : cohom A q) (m : ℕ)
    (t : rationalTorsion A q (m + 1)) :
    (ATower.base q).map (Nat.le_succ m) ((divisionTorsorH1 A q (m + 1) s).symm (x (m + 1)) t) =
      (divisionTorsorH1 A q m s).symm (x m) (Add.Tate.transition q m t) := by
  let χ := (divisionTorsorH1 A q (m + 1) s).symm (x (m + 1))
  obtain ⟨ψ, hψ, _⟩ := existsUnique_reducedCharacter A q m χ
  have h := divisionTorsorH1_reduction A q m s χ ψ hψ
  change (Et.tower A.scheme.left q 1).map (Nat.le_succ m)
    (divisionTorsorH1 A q (m + 1) s ((divisionTorsorH1 A q (m + 1) s).symm (x (m + 1)))) = _ at h
  rw [LinearEquiv.apply_symm_apply, x.compat] at h
  rw [h, LinearEquiv.symm_apply_apply]
  exact (hψ t).symm

private def pairingResidues (x : cohom A q) : tate A q →+ (ATower.base q).Lim where
  toFun t := limitOfAdjacent q (ATower.base q)
    (fun m => (divisionTorsorH1 A q m s).symm (x m) (t.val m)) (fun m => by
      rw [inverseCharacter_reduction A q s x m, t.property m])
  map_zero' := by
    apply ATower.Lim.ext
    intro m
    exact map_zero ((divisionTorsorH1 A q m s).symm (x m))
  map_add' t u := by
    apply ATower.Lim.ext
    intro m
    exact map_add ((divisionTorsorH1 A q m s).symm (x m)) (t.val m) (u.val m)

private def residueEquiv : ℤ_[q] ≃ₗ[ℤ_[q]] (ATower.base q).Lim :=
  LinearEquiv.ofBijective (ATower.baseLift q) (ATower.baseLift_bijective q)

private def integralPair (x : cohom A q) : Module.Dual ℤ_[q] (tate A q) :=
  (residueEquiv q).symm.toLinearMap.comp (adicLinear q (pairingResidues A q s x))

private lemma integralPair_residue (x : cohom A q) (t : tate A q) (m : ℕ) :
    PadicInt.toZModPow m (integralPair A q s x t) =
      (divisionTorsorH1 A q m s).symm (x m) (t.val m) :=
  congrArg (fun z : (ATower.base q).Lim => z m) ((residueEquiv q).apply_symm_apply (pairingResidues A q s x t))

/-- The pairing of integral étale classes with compatible division points. -/
def integralDivisionDualMap : cohom A q →ₗ[ℤ_[q]] Module.Dual ℤ_[q] (tate A q) where
  toFun := integralPair A q s
  map_add' x y := by
    apply LinearMap.ext
    intro t
    apply PadicInt.ext_of_toZModPow.mp
    intro m
    rw [LinearMap.add_apply, map_add, integralPair_residue, integralPair_residue,
      integralPair_residue, ATower.Lim.add_apply, map_add, LinearMap.add_apply]
  map_smul' a x := by
    apply LinearMap.ext
    intro t
    apply PadicInt.ext_of_toZModPow.mp
    intro m
    rw [LinearMap.smul_apply, smul_eq_mul, map_mul, integralPair_residue,
      integralPair_residue, ATower.Lim.smul_apply]
    change ((divisionTorsorH1 A q m s).symm (PadicInt.toZModPow m a • x m)) (t.val m) = _
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rfl

@[simp] theorem integralDivisionDualMap_residue (x : cohom A q) (t : tate A q) (m : ℕ) :
    PadicInt.toZModPow m (integralDivisionDualMap A q s x t) =
      (divisionTorsorH1 A q m s).symm (x m) (t.val m) := integralPair_residue A q s x t m

private abbrev evaluate (m : ℕ) : tate A q →ₗ[ℤ_[q]] rationalTorsion A q m :=
  Evaluation.Tate.evaluate q m

private def functionalResidue (f : Module.Dual ℤ_[q] (tate A q)) (m : ℕ) :
    tate A q →ₗ[ℤ_[q]] ZMod (q ^ m) := (Algebra.linearMap ℤ_[q] (ZMod (q ^ m))).comp f

omit [CharZero k] [IsAlgClosed k] [ArtinKit] in
private lemma evalKer_le_functionalResidue (f : Module.Dual ℤ_[q] (tate A q)) (m : ℕ) :
    (evaluate A q m).ker ≤ (functionalResidue A q f m).ker := by
  intro t ht
  obtain ⟨u, rfl⟩ := (Evaluation.Tate.evaluate_eq_zero_iff q m t).mp (LinearMap.mem_ker.mp ht)
  rw [LinearMap.mem_ker, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, map_nsmul]
  exact (ATower.base q).kill m (functionalResidue A q f m u)

private def reducedFunctional (f : Module.Dual ℤ_[q] (tate A q)) (m : ℕ) :
    rationalTorsion A q m →ₗ[ZMod (q ^ m)] ZMod (q ^ m) :=
  let e := (evaluate A q m).quotKerEquivOfSurjective (GeometricDivision.geometricTate_evaluate_surjective A q m)
  let h := ((evaluate A q m).ker.liftQ (functionalResidue A q f m)
    (evalKer_le_functionalResidue A q f m)).comp e.symm.toLinearMap
  h.toAddMonoidHom.toZModLinearMap (q ^ m)

omit [ArtinKit] in
private lemma reducedFunctional_eval (f : Module.Dual ℤ_[q] (tate A q)) (m : ℕ) (t : tate A q) :
    reducedFunctional A q f m (t.val m) = PadicInt.toZModPow m (f t) := by
  let e := (evaluate A q m).quotKerEquivOfSurjective (GeometricDivision.geometricTate_evaluate_surjective A q m)
  have he : e (Submodule.Quotient.mk t) = t.val m :=
    LinearMap.quotKerEquivOfSurjective_apply_mk _ _ _
  change ((evaluate A q m).ker.liftQ (functionalResidue A q f m)
    (evalKer_le_functionalResidue A q f m)) (e.symm (t.val m)) = _
  rw [← he, LinearEquiv.symm_apply_apply, Submodule.liftQ_apply]
  rfl

omit [ArtinKit] in
private lemma reducedFunctional_transition (f : Module.Dual ℤ_[q] (tate A q)) (m : ℕ)
    (t : rationalTorsion A q (m + 1)) :
    reducedFunctional A q f m (Add.Tate.transition q m t) =
      (ATower.base q).map (Nat.le_succ m) (reducedFunctional A q f (m + 1) t) := by
  obtain ⟨z, rfl⟩ := GeometricDivision.geometricTate_evaluate_surjective A q (m + 1) t
  change reducedFunctional A q f m (Add.Tate.transition q m (z.val (m + 1))) =
    (ATower.base q).map (Nat.le_succ m) (reducedFunctional A q f (m + 1) (z.val (m + 1)))
  rw [z.property m, reducedFunctional_eval, reducedFunctional_eval]
  exact ((ATower.baseLift q (f z)).compat (Nat.le_succ m)).symm

set_option maxHeartbeats 1000000 in
private theorem integralDivisionDualMap_bijective : Function.Bijective (integralDivisionDualMap A q s) := by
  constructor
  · intro x y h
    apply ATower.Lim.ext
    intro m
    apply (divisionTorsorH1 A q m s).symm.injective
    apply LinearMap.ext
    intro t
    obtain ⟨z, rfl⟩ := GeometricDivision.geometricTate_evaluate_surjective A q m t
    exact (integralDivisionDualMap_residue A q s x z m).symm.trans
      ((congrArg (fun u : Module.Dual ℤ_[q] (tate A q) => PadicInt.toZModPow m (u z)) h).trans
        (integralDivisionDualMap_residue A q s y z m))
  · intro f
    let x := limitOfAdjacent q (Et.tower A.scheme.left q 1)
      (fun m => divisionTorsorH1 A q m s (reducedFunctional A q f m))
      (fun m => divisionTorsorH1_reduction A q m s _ _ (reducedFunctional_transition A q f m))
    refine ⟨x, LinearMap.ext fun t => PadicInt.ext_of_toZModPow.mp fun m => ?_⟩
    rw [integralDivisionDualMap_residue]
    change (divisionTorsorH1 A q m s).symm
      (divisionTorsorH1 A q m s (reducedFunctional A q f m)) (t.val m) = _
    rw [LinearEquiv.symm_apply_apply, reducedFunctional_eval]

/-- Integral étale cohomology in degree one is the linear dual of the Tate module. -/
def integralDivisionDual : Et.cohomZ A.scheme.left q 1 ≃ₗ[ℤ_[q]]
    Module.Dual ℤ_[q] (Add.schemeTateModule A.scheme (Over.mk (𝟙 (Sp k))) q) :=
  LinearEquiv.ofBijective (integralDivisionDualMap A q s) (integralDivisionDualMap_bijective A q s)

/-- The residue of the integral pairing is evaluation of the finite-level
character on the corresponding division point. -/
@[simp] theorem integralDivisionDual_residue (x : cohom A q) (t : tate A q) (m : ℕ) :
    PadicInt.toZModPow m (integralDivisionDual A q s x t) =
      (divisionTorsorH1 A q m s).symm (x m) (t.val m) := integralDivisionDualMap_residue A q s x t m

section Transport

variable {S : Scheme.{0}} (B : AbelianScheme g S) (b : Sp k ⟶ S)
  (u : Sp k ≅ Sp k) (hu : u.hom ≫ b = b)

set_option maxHeartbeats 1200000 in
/-- Pullback of integral étale classes along a base automorphism is adjoint to
transport of division points along the inverse base automorphism. -/
theorem integralDivisionDual_baseAutomorphism
    (x : cohom (B.pullback b) q) (t : tate (B.pullback b) q) :
    integralDivisionDual (B.pullback b) q s (Et.pullZ q 1 (baseAutomorphismMap B b u hu) x) t =
      integralDivisionDual (B.pullback b) q s x
        (Add.Tate.map q (baseAutomorphismPoints B b u hu).toAdditive t) := by
  apply PadicInt.ext_of_toZModPow.mp
  intro m
  rw [integralDivisionDual_residue, integralDivisionDual_residue]
  let C := B.pullback b
  let E := divisionTorsorH1 C q m s
  let f := baseAutomorphismMap B b u hu
  let φ := baseAutomorphismTorsion B b u hu q m
  have h := divisionTorsorH1_baseAutomorphism B b u hu q m s (E.symm (x m))
  change (Et.pull (ZMod (q ^ m)) f).H 1 (E (E.symm (x m))) = E ((E.symm (x m)).comp φ) at h
  rw [E.apply_symm_apply] at h
  change (E.symm ((Et.pull (ZMod (q ^ m)) f).H 1 (x m))) (t.val m) = (E.symm (x m)) (φ (t.val m))
  rw [h, E.symm_apply_apply, LinearMap.comp_apply]

end Transport

end
end MumfordTateAbelian.DivisionTorsor
