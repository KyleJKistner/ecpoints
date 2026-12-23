import MRField.OldLedger
import MRField.SampleLedger
import MRField.BudgetCounter

/-! # The density conclusion from the geometric constituents alone -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 10500
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Sampling
open Primes Ray Auxiliary Sites Euler Primes.Cells
open scoped Topology
variable {k : Type} [Field k] [NumberField k]
  {L : IntermediateField ℚ ℂ} [NumberField L] {h : Arch.number k ≤ L}
  {p m t d l cap colors q n r R : ℕ} [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
  {A : Type} {c : Atom (Arch.number k) (p^(m+1)) → A}
  {H a b U ε : ℝ} {x B i j J : ℕ} {V : SAV.AbVar k}


open ChangeLattice QAInterp MRChecks.Tags
attribute [local instance 5000] pieceAdd pieceModule
variable [Algebra k ℂ] (C : ConstituentsAt V p t) (Z : C.Precision B)
    (W : Series.Window s byOrder (budget_event V p t (m+1) B R)
      (Change.obstacles V p t (m+1)) a b J ε p d (shadeCount V p Z.q) (2*Z.q+2)
        (ChangeLattice.cap V p Z.q Z.r))


theorem resolve (he : 0 < ε) (ht : t ≤ m) (odd : 2 < p)
    (reserve : ReservedLayer V s Z.q) :
    Resolved C Z W he ht := by
  let n := QAInterp.recordingDepth W.count Z.q
  letI := @Fintype.ofFinite _ (C.finite_scenarios W.count Z.q Z.r B)
  letI := @Fintype.ofFinite _ (ink_finite V p m t W.count n R Z.q C.I)
  letI := @Fintype.ofFinite _ (finite_alphabet C.pieces Z.q Z.r)
  have hn : 1 < p^(m+1) := one_lt_pow₀ hp.out.one_lt (Nat.succ_ne_zero m)
  have prec : W.count+Z.q ≤ n := by dsimp only [n,recordingDepth]; omega
  intro stage w cand v chosen left right ex fr hz ho
  constructor
  · exact Series.Window.actual_sample C Z W he hn ht (fun _ => 0) stage w cand v fr
      odd reserve prec chosen left right ex hz ho (by omega)
  exact Series.Window.actual_old C Z W he hn ht (fun _ => 0) stage w cand v fr
    odd reserve prec chosen left right ex hz ho

theorem question_of_constituents (data : ∀ i, ConstituentsAt V p i) (odd : 2 < p) :
    QuestionA V p (m+1) := by
  apply question_of_layers data odd ∅
  intro K _ h' y t₀ ht B₀ Z₀ _ res a₀ b₀ ε₀ J₀ R₀ d₀ he W₀
  exact resolve (data t₀) Z₀ W₀ he ht odd res

end Sampling
end MRField
#print axioms MRField.Sampling.resolve
#print axioms MRField.Sampling.question_of_constituents
