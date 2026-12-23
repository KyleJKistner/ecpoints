import MRChecks.OldSpaces

/-!
# From localization experiments to a common residual tail estimate

The choice of order is internal. Each stratum must allow the local
experiment in every order with the requested counts. Different strata
can carry the primal and dual problems and have different sample spaces.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.RankData
open Finset Real MRChecks.Quotas MRChecks.Balance MRChecks.Histories
open scoped BigOperators

variable {P : Bounds} {I : Type} [Fintype I]

structure Stage (P : Bounds) (I : Type) [Fintype I] where
  H : Type
  N : I → ℕ
  score : H → I → ℝ
  split : I → ℝ
  outside : H → ℝ
  total : Totals P N score split outside

variable {Ω H : Type} [DecidableEq Ω] (T : Process Ω H)

inductive Local (P : Bounds) (U : H) (i : ℕ) (running z : ℝ) (s : Finset Ω) : Prop where
  | dead (killed : ∀ x ∈ s, T.live (i+1) x = false)
  | active (r : ℝ)
      (seen : ∀ x ∈ s, T.live i x = true ∧ T.rank U i x = r)
      (inc : ∀ x ∈ s, T.rank U (i+1) x ≤ r + P.D)
      (dual : ∀ x ∈ s, r - T.dual U i x ≤ running + P.D)
      (tested : ∀ x ∈ s, large P T U i x →
        Nonempty (OldSpaces.Source P T U i s r z x))

theorem history (U : H) (i : ℕ) (running z : ℝ) (s : Finset Ω)
    (pos : ∀ x, 0 ≤ T.weight x) (h : Local T P U i running z s) :
    History P T U i running z s := by
  cases h with
  | dead e => exact History.killed e
  | active r a b c d =>
    exact Localize.step P T U i s r z running pos a b c
      (fun x hx h => OldSpaces.certificate h (d x hx h).some)

structure Trial (S : Stage P I) (f : ℕ → I) (b : ℕ) (cost : ℝ) where
  Ω : Type
  [fin : Fintype Ω]
  [deq : DecidableEq Ω]
  T : Process Ω S.H
  dim : S.H → ℕ
  top : S.H
  depth : dim top < P.depth
  less : ∀ U, ∀ V ∈ T.lower U, dim V < dim U
  limit : ∀ U, (T.lower U).card ≤ P.branches
  nonnegative : ∀ x, 0 ≤ T.weight x
  mass : (∑ x, T.weight x) ≤ 1
  start : ∀ U x, T.rank U 0 x ≤ P.R * size S.N + P.D
  comparison : cost ≤ ∑ x ∈ ResidualTail.high b (size S.N) T top, T.weight x
  localize : ∀ U i, i < size S.N →
    ∃ (K : Type) (_f : Fintype K) (_d : DecidableEq K) (label : Ω → K),
    ∀ k, Local T P U i
      (S.outside U + ∑ t ∈ range i, S.score U (f t))
      (net S.score S.split U (f i)) (univ.filter (fun x => label x = k))

attribute [instance] Trial.fin Trial.deq

variable {S : Stage P I} {f : ℕ → I} {b : ℕ} {cost : ℝ}

theorem data (e : Trial S f b cost) :
    ResidualTail.Data P S.N S.score S.split S.outside f e.T e.dim e.top := by
  refine ⟨e.depth,e.less,e.limit,e.nonnegative,e.mass,e.start,?_⟩
  intro U i hi
  obtain ⟨K,kf,kd,L,h⟩ := e.localize U i hi
  exact ⟨K,kf,kd,L,fun k => history _ _ _ _ _ _ e.nonnegative (h k)⟩

structure Distribution (P : Bounds) (I : Type) [Fintype I] [DecidableEq I] (b : ℕ) where
  J : Type
  [groups : Fintype J]
  w : J → ℝ
  pos : ∀ j, 0 ≤ w j
  norm : (∑ j, w j) ≤ 2
  stage : J → Stage P I
  cost : J → ℝ
  trials : ∀ j f, count f (size (stage j).N) = (stage j).N →
    Nonempty (Trial (stage j) f b (cost j))

attribute [instance] Distribution.groups
variable [DecidableEq I] (D : Distribution P I b)

def bill := ∑ j, D.w j * D.cost j

variable [Nonempty I]

theorem combine : ∃ d : Tight.Mixture (constants P (Fintype.card I)) b,
    bill D ≤ Tight.charge _ d := by
  choose order eq ok using fun j => Quotas.order P _ _ _ _ (D.stage j).total
  let a := fun j => (D.trials j (order j) (eq j)).some
  let run := fun j => ResidualTail.experiment P _ _ _ _ (order j)
    (a j).T (a j).dim (a j).top (D.stage j).total (ok j) (data (a j))
  let big := fun j => ResidualTail.high b (size (D.stage j).N) (a j).T (a j).top
  have mark : ∀ j, ∀ x ∈ big j, (b:ℝ)+1 ≤ (run j).z (run j).top (run j).n x := by
    intro j x hx
    obtain ⟨live,large⟩ := (mem_filter.mp hx).2
    change (b:ℝ)+1 ≤ value P (size (D.stage j).N) (a j).T (a j).top (size (D.stage j).N) x
    simp only [value,live,barrier,sub_self,mul_zero,sub_zero,↓reduceIte]
    exact (add_le_add large le_rfl).trans (add_one_le_exp _)
  refine ⟨⟨D.J,D.w,D.pos,D.norm,run,big,mark⟩,?_⟩
  exact sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (a j).comparison (D.pos j)

end MRChecks.RankData
#print axioms MRChecks.RankData.combine
