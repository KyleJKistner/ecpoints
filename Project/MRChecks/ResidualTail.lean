import MRChecks.Histories

/-!
# From total scores and local rank tests to tightness

The choice of permutation depends on the multiplicities and is made
before the experiment. The tail bound depends only on the fixed
parameters and the number of types. The input makes no assumptions
on the moments or on products of transition coefficients.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.ResidualTail
open Finset Real MRChecks.Quotas MRChecks.Histories MRChecks.Balance
open scoped BigOperators

variable {Ω I H : Type} [DecidableEq Ω] [Fintype Ω] [Fintype I]
    (P : Bounds) (N : I → ℕ) (score : H → I → ℝ)
    (split : I → ℝ) (outside : H → ℝ) (f : ℕ → I)
    (T : Process Ω H) (dim : H → ℕ) (top : H)

structure Data : Prop where
  depth : dim top < P.depth
  less : ∀ U, ∀ V ∈ T.lower U, dim V < dim U
  limit : ∀ U, (T.lower U).card ≤ P.branches
  nonnegative : ∀ x, 0 ≤ T.weight x
  mass : (∑ x, T.weight x) ≤ 1
  start : ∀ U x, T.rank U 0 x ≤ P.R * size N + P.D
  histories : ∀ U i, i < size N →
    ∃ (K : Type) (_f : Fintype K) (_d : DecidableEq K) (label : Ω → K),
    ∀ k, History P T U i
      (outside U + ∑ t ∈ range i, score U (f t))
      (net score split U (f i)) (univ.filter (fun x => label x = k))

variable (assumptions : Totals P N score split outside)
    (ok : Good P N score split outside f)
    (h : Data P N score split outside f T dim top)

def experiment : Tight.Run (constants P (Fintype.card I)) where
  Ω := Ω
  H := H
  dimension := dim
  top := top
  bounded := h.depth
  sub := T.lower
  desc := h.less
  card := h.limit
  n := size N
  a := factor P score split f
  pa := by intro U i; exact (exp_pos _).le
  intervals := ok.products
  w := T.weight
  pw := h.nonnegative
  normalized := h.mass
  z := value P (size N) T
  pz := nonneg P (size N) T
  start := by
    intro U x
    change value P (size N) T U 0 x ≤ exp (ceiling P (Fintype.card I))
    unfold value
    split
    · apply exp_le_exp.mpr
      have dp := P.dpos
      have sp : 0 ≤ slack P (Fintype.card I) := by unfold slack; positivity
      simp only [barrier,Nat.cast_zero,sub_zero,ceiling]
      linarith [P.rpos,P.mpos,h.start U x]
    · exact (exp_pos _).le
  steps := by
    intro U i hi
    obtain ⟨K,kf,kd,L,g⟩ := h.histories U i hi
    exact ⟨K,kf,kd,L,fun k => moment P (Fintype.card I) _ T U i hi
      (assumptions.bounded_net U (f i)) (ok.level U i hi.le) (g k)⟩

def high (cut : ℕ) (n : ℕ) (T : Process Ω H) (top : H) :=
  univ.filter (fun x => T.live n x = true ∧ (cut:ℝ) ≤ T.rank top n x)

include assumptions ok h in
theorem tail (cut : ℕ) :
    (∑ x ∈ high cut (size N) T top, T.weight x) * ((cut:ℝ)+1) ≤
      Tight.budget (constants P (Fintype.card I)) := by
  let e := experiment P N score split outside f T dim top assumptions ok h
  apply Tight.tail _ e cut (high cut (size N) T top)
  intro x hx
  obtain ⟨live,big⟩ := (mem_filter.mp hx).2
  change (cut:ℝ)+1 ≤ value P (size N) T top (size N) x
  simp only [value,live,barrier,sub_self,mul_zero,sub_zero,↓reduceIte]
  exact (add_le_add big le_rfl).trans (add_one_le_exp _)

include assumptions in
omit [Fintype Ω] [DecidableEq Ω] in
theorem uniform [DecidableEq I] [Nonempty I] :
    ∃ f, count f (size N) = N ∧
      ∀ (Ω : Type) [DecidableEq Ω] [Fintype Ω] (T : Process Ω H) (dim : H → ℕ) (top : H),
        Data P N score split outside f T dim top → ∀ cut : ℕ,
        (∑ x ∈ high cut (size N) T top, T.weight x) * ((cut:ℝ)+1) ≤
          Tight.budget (constants P (Fintype.card I)) := by
  obtain ⟨g,eq,good⟩ := Quotas.order P N score split outside assumptions
  exact ⟨g,eq,fun _ _ _ T dim top data =>
    tail P N score split outside g T dim top assumptions good data⟩

end MRChecks.ResidualTail
#print axioms MRChecks.ResidualTail.uniform
