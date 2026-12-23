-- Yao Xu, Apache-2.0. Imports relocated from Bridge to MRField.Release.MRGeometry.Xu.
import MRField.Release.MRGeometry.Xu.DivisionH1
import OAI.NumberTheory.Transcendence.Deep.Et.Adic

/-! # Reduction of the division-character comparison -/

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Deep
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Abelian.Schemes
open OAI.AlgebraicGeometry.AbelianScheme.TateComparison

namespace MumfordTateAbelian.DivisionTorsor

noncomputable section

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
variable {g : ℕ} (A : AbelianScheme g (Sp k))
variable (q : ℕ) [Fact q.Prime] (m : ℕ)

local instance divisionLevelNeZero (n : ℕ) : NeZero (q ^ n) :=
  ⟨pow_ne_zero _ (Fact.out : q.Prime).ne_zero⟩

private abbrev transition : rationalTorsion A q (m + 1) →+ rationalTorsion A q m :=
  Add.Tate.transitionAdd q m

private abbrev reduce : ZMod (q ^ (m + 1)) →+ ZMod (q ^ m) :=
  (ATower.base q).map (Nat.le_succ m)

private lemma transition_surjective : Function.Surjective (transition A q m) := by
  intro x
  obtain ⟨y, hy⟩ := GeometricDivision.geometricTate_evaluate_surjective A q m x
  exact ⟨y.val (m + 1), (y.property m).trans hy⟩

private lemma reduce_character_eq_zero
    (χ : rationalTorsion A q (m + 1) →ₗ[ZMod (q ^ (m + 1))] ZMod (q ^ (m + 1)))
    {x : rationalTorsion A q (m + 1)} (hx : transition A q m x = 0) :
    reduce q m (χ x) = 0 := by
  obtain ⟨y, hy⟩ := GeometricDivision.geometricPoint_divisible A (q ^ m) x.val
  have hx' : q • x.val = 0 := congrArg Subtype.val hx
  have hkill : q ^ (m + 1) • y = 0 := by
    rw [pow_succ, mul_nsmul, hy, hx']
  have he : x = (q ^ m) • (⟨y, hkill⟩ : rationalTorsion A q (m + 1)) := Subtype.ext hy.symm
  rw [he, map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod (q ^ m)),
    ZMod.natCast_self, zero_smul]

/-- Coefficient reduction of a character factors uniquely through multiplication
by `q` on the next torsion level. -/
theorem existsUnique_reducedCharacter
    (χ : rationalTorsion A q (m + 1) →ₗ[ZMod (q ^ (m + 1))] ZMod (q ^ (m + 1))) :
    ∃! ψ : rationalTorsion A q m →ₗ[ZMod (q ^ m)] ZMod (q ^ m),
      ∀ x : rationalTorsion A q (m + 1), ψ (Add.Tate.transition q m x) =
        (ATower.base q).map (Nat.le_succ m) (χ x) := by
  let t := transition A q m
  let c := (reduce q m).comp χ.toAddMonoidHom
  have ht := transition_surjective A q m
  have e (x y : rationalTorsion A q (m + 1)) (h : t x = t y) : c x = c y := by
    have hz : t (x - y) = 0 := by rw [map_sub, h, sub_self]
    exact sub_eq_zero.mp ((map_sub c x y).symm.trans (reduce_character_eq_zero A q m χ hz))
  let ψ : rationalTorsion A q m → ZMod (q ^ m) := fun x => c (ht x).choose
  have hψ (x : rationalTorsion A q (m + 1)) : ψ (t x) = c x :=
    e (ht (t x)).choose x (ht (t x)).choose_spec
  let ψAdd : rationalTorsion A q m →+ ZMod (q ^ m) :=
    { toFun := ψ
      map_zero' := by rw [← map_zero t, hψ, map_zero]
      map_add' := by
        intro x y
        obtain ⟨x, rfl⟩ := ht x
        obtain ⟨y, rfl⟩ := ht y
        rw [← map_add t, hψ, hψ, hψ, map_add] }
  refine ⟨ψAdd.toZModLinearMap (q ^ m), hψ, fun φ hφ => ?_⟩
  ext x
  obtain ⟨x, rfl⟩ := ht x
  exact (hφ x).trans (hψ x).symm

variable (s : k →+* ℂ) [ArtinKit]

set_option maxHeartbeats 1000000 in
/-- The torsor comparison carries character reduction to the transition in the
finite étale cohomology tower. -/
theorem divisionTorsorH1_reduction
    (χ : rationalTorsion A q (m + 1) →ₗ[ZMod (q ^ (m + 1))] ZMod (q ^ (m + 1)))
    (ψ : rationalTorsion A q m →ₗ[ZMod (q ^ m)] ZMod (q ^ m))
    (hψ : ∀ x : rationalTorsion A q (m + 1), ψ (Add.Tate.transition q m x) =
        (ATower.base q).map (Nat.le_succ m) (χ x)) :
    (Et.tower A.scheme.left q 1).map (Nat.le_succ m) (divisionTorsorH1 A q (m + 1) s χ) =
      divisionTorsorH1 A q m s ψ := by
  let X := A.scheme.left
  let S := EtSite X
  let U := Sh.const S Unit
  let f := Geom.id S
  let j := Sh.Piece.unit f U
  let l := Sh.Piece.ofHom (divisionRefinement A q m)
  let high := constantDivisionTorsor A q (m + 1)
  let low := constantDivisionTorsor A q m
  let surjHigh := divisionProjection_surjective A (q ^ (m + 1))
  let surjLow := divisionProjection_surjective A (q ^ m)
  let z := high.classOfCharacter surjHigh χ.toAddMonoidHom
  let w := low.classOfCharacter surjLow ψ.toAddMonoidHom
  let φ := (reduce q m).comp χ.toAddMonoidHom
  have hz : (AbSh.Arrow.const f (reduce q m)).H 1 z = high.classOfCharacter surjHigh φ :=
    high.classOfCharacter_pull high f (reduce q m) j (Sh.Piece.id _) (fun _ _ => rfl)
      surjHigh surjHigh χ.toAddMonoidHom φ (fun _ _ => rfl)
  have hw : w = high.classOfCharacter surjHigh φ := by
    have e := low.classOfCharacter_pull high f (AddMonoidHom.id _) j l (fun _ _ => rfl)
      surjLow surjHigh ψ.toAddMonoidHom φ (fun p x => by
        change ψ (divisionDifference A q m p (divisionRefinement A q m p (x.val 0))
          (divisionRefinement A q m p (x.val 1))) =
          reduce q m (χ (divisionDifference A q (m + 1) p (x.val 0) (x.val 1)))
        exact (congrArg ψ (divisionDifference_refinement A q m p (x.val 0) (x.val 1))).trans (hψ _))
    change (AbSh.Arrow.id (AbSh.const S (ZMod (q ^ m)))).H 1 w = _ at e
    simpa only [AbSh.Arrow.id_H, AddMonoidHom.id_apply] using e
  rw [Et.tower_map, divisionTorsorH1_apply, divisionTorsorH1_apply]
  change (Et.post X (reduce q m)).H 1 (etaleAbEquiv _ X 1 z) = etaleAbEquiv _ X 1 w
  have e := etaleAbEquiv_natural (ZMod (q ^ (m + 1))) (𝟙 X) (reduce q m) 1 z
  rw [EtSite.map_id, Et.pull_id, Cx.Hom.id_H, AddMonoidHom.id_apply] at e
  rw [← e, hz, hw]

end
end MumfordTateAbelian.DivisionTorsor
