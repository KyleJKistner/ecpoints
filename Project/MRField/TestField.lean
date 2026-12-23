import MRField.RowImage
import MRChecks.Localize

/-! # A common finite quotient and the exact bad fraction on every fixed-field fibre -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace MRField.Detection
open MRChecks MRChecks.ScalarRows MRChecks.EvaluationLists Module LinearMap
open scoped Classical
variable {G D I : Type} [Group G] [Group D] {p d : ℕ} [hp : Fact p.Prime]
    {φ : G →* D} {S Y : Space p φ} (χ : I → Functional S)
    (q : Lists (I := I) S Y d) (σ : G)

namespace Packet

abbrev first : I × Fin d → S.E := fun i => q.primal i.1 i.2

abbrev down := recordMap S Y (first q) q.dual

theorem respects {g t : G} (he : down q g = down q t) :
    ∀ j, value χ q j g = value χ q j t := by
  have h := (record_iff S Y (first q) q.dual g t).mp he
  have hx := congrArg (fun z => z.2.1) h
  have hy := congrArg (fun z => z.2.2) h
  intro j
  funext i
  cases j with
  | some j => exact congrArg (χ j) (congrFun hx (j,i))
  | none => exact congrArg q.test (congrFun hy i)

def quotient (R : Set D) : FrobRecord.Quotient χ q where
  G := recordGroup S Y (first q) q.dual
  down := down q
  onto := QuotientGroup.mk'_surjective _
  fixed := base S Y (first q) q.dual
  agrees _ := rfl
  allowed := R
  respects _ _ := respects χ q

theorem score (R : Set D) [Fintype I]
    [Fintype (FrobRecord.RowsOf χ q (quotient χ q R))]
    [Nonempty (FrobRecord.RowsOf χ q (quotient χ q R))]
    (hi : ∀ j, independent (value χ q j) φ) :
    let F := FrobRecord.F χ q (quotient χ q R)
    ∑ _g ∈ Localize.failures F,
      1 / (Fintype.card (FrobRecord.RowsOf χ q (quotient χ q R)) : ℝ) ≤
        Fintype.card (Option I) / (p:ℝ)^d :=
  Localize.rows _ (Rows.all (FrobRecord.rowsOf χ q _ hi))

theorem pass [Fintype I] (R : Set D) (hall : complete χ)
    {y : FrobRecord.RowsOf χ q (quotient χ q R)}
    [Fintype (FrobRecord.RowsOf χ q (quotient χ q R))]
    (he : y.val = down q σ)
    (hy : y ∉ Localize.failures (FrobRecord.F χ q (quotient χ q R))) :
    Function.Surjective (S.x σ) ∧ ∃ e, Y.x σ e ≠ 0 := by
  apply success χ q σ hall
  intro j hj
  apply hy
  apply (Localize.mem _ _).mpr
  refine ⟨j,?_⟩
  exact (respects χ q ((Function.surjInv_eq (quotient χ q R).onto y.val).trans he) j).trans hj

end Packet
end MRField.Detection
#print axioms MRField.Detection.Packet.score
#print axioms MRField.Detection.Packet.pass
