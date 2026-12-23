import MRField.Release.ScoutCovariant
import MRField.LocalCondition
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Analysis.Complex.Cardinality

/-!
# Compatible algebraic embeddings at every completion

Generalize the distances argument of OAI's Local.StdEmb to a metric
space with a countable dense image. Extend the fixed embedding of the
global algebraic closure using its countability and Fields.algHom_trdeg.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
namespace MRScout.Embed
open Cardinal OAI.NumberTheory.Transcendence
open scoped Classical

theorem dense {I X : Type} [MetricSpace X] (f : I → X) (hf : DenseRange f)
    (h : #I = ℵ₀) : #X ≤ 𝔠 := by
  let d : X → I → ℝ := fun x i => dist x (f i)
  have hi : Function.Injective d := by
    intro x y he
    have H : dist x = dist y := hf.equalizer (by fun_prop) (by fun_prop) he
    exact dist_eq_zero.mp ((congrFun H y).trans (dist_self _))
  apply (mk_le_of_injective hi).trans
  rw [mk_arrow, mk_real,h,lift_id,lift_id,continuum_power_aleph0]

theorem number (J : Type) [Field J] [NumberField J] : #J = ℵ₀ := by
  apply le_antisymm _ (aleph0_le_mk J)
  exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ J).trans
    (max_le Cardinal.mkRat.le le_rfl)

theorem place {J : Type} [Field J] [NumberField J] (v : SAV.Place J) : #v.Completion ≤ 𝔠 := by
  cases v with
  | infinite v =>
    exact dense _ (NumberField.InfinitePlace.Completion.denseRange_coe v)
      ((mk_congr (WithAbs.equiv v.1).toEquiv).trans (number J))
  | finite v => exact dense _ (v.denseRange_algebraMap J) (number J)

theorem enough {F E : Type} [Field F] [Field E] [Algebra F E] [Algebra F ℂ]
    (hf : #F ≤ ℵ₀) (he : #E ≤ 𝔠) : Nonempty (E →ₐ[F] ℂ) := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis F E
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis F ℂ
  have e : #ℂ = #t :=
    IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht hf
      (aleph0_lt_continuum.trans_eq mk_complex.symm)
  apply Fields.algHom_trdeg
  rw [← hs.cardinalMk_eq_trdeg,← ht.cardinalMk_eq_trdeg,← e,mk_complex]
  exact lift_le.mpr ((mk_set_le s).trans he)

variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
  [Algebra k ℂ] [NumberField K] (f : SAV.Lift k K L)

theorem compatible (j : AlgebraicClosure K →ₐ[k] ℂ) (hl : #L ≤ 𝔠) :
    ∃ u : AlgebraicClosure L →ₐ[k] ℂ, ∀ z, u (f.top z) = j z := by
  have hk : #(AlgebraicClosure K) ≤ ℵ₀ :=
    (Algebra.IsAlgebraic.cardinalMk_le_max K _).trans
      (max_le (number K).le le_rfl)
  have he : #(AlgebraicClosure L) ≤ 𝔠 :=
    (Algebra.IsAlgebraic.cardinalMk_le_max L _).trans (max_le hl aleph0_le_continuum)
  let : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := f.top.toAlgebra
  let : Algebra (AlgebraicClosure K) ℂ := j.toAlgebra
  let : IsScalarTower k (AlgebraicClosure K) (AlgebraicClosure L) :=
    IsScalarTower.of_algebraMap_eq (fun x => (f.top.commutes x).symm)
  let : IsScalarTower k (AlgebraicClosure K) ℂ :=
    IsScalarTower.of_algebraMap_eq (fun x => (j.commutes x).symm)
  obtain ⟨e⟩ := enough hk he
  exact ⟨e.restrictScalars k,fun z => e.commutes z⟩

end MRScout.Embed
#print axioms MRScout.Embed.place
#print axioms MRScout.Embed.compatible
