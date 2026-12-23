import MRField.MarkedPanel
import MRField.CenteredPhase

/-!
# A prime test given a finite quotient of the common marking

The bounds are uniform in the prescribed old readings and in the
choice of the quotient. In particular there is no loss proportional
to the number of histories.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Sampling
open Primes Ray Auxiliary Sites Euler Primes.Cells
open scoped Topology
variable {k : Type} [Field k] [NumberField k]
  {L : IntermediateField ℚ ℂ} [NumberField L] {h : Arch.number k ≤ L}
  {p m n : ℕ} [hp : Fact p.Prime] [NeZero n] {s : Setup h n}
  {A : Type} {c : Atom (Arch.number k) n → A}
  {H a b U ε : ℝ} {x B i j J : ℕ} {E : Character k → Prop}


open Frobenius Arrays
namespace Experiment.Axes.Panel
open Symbols Finset Local IntermediateField
open scoped BigOperators
variable {l : ℕ} {e : Experiment s c E x U a b i J ε} {r : e.Axes l}
    {P : e.Vector → Prop} {F : r.Panel P} {hn : 1 < n} {j : Fin l} {M : Menu L n}
    {C : ℝ} [NeZero m]

structure Probe (F : r.Panel P) (M : Menu L n) (m : ℕ) (C : ℝ) where
  D : Type
  [group : Group D]
  [finite : Fintype D]
  proj : M.G →* D
  surj : Function.Surjective proj
  divides : m ∣ M.N
  exponent : ∀ y : D, y^m = 1
  bound : (Nat.card D : ℝ) ≤ C^i
  onto : Function.Surjective (proj.comp M.q)
  constant : IsLocallyConstant (proj.comp M.q)
  R : Finset Nat.Primes
  contains : F.excluded ⊆ R
  quiet : Sites.Quiet (proj.comp M.q) R
  size : (R.card:ℝ) ≤ C^i
  cap : ∀ w ∈ R, (w.val:ℝ) ≤ max U (2*x)
  restriction : D →* GroupOf r.Outside n
  reads : restriction.comp (proj.comp M.q) = groupMap s.primitive (inc h) F.poles

attribute [instance] Probe.group Probe.finite

namespace Probe
variable (Q : Probe F M m C)

abbrev Fibre (j : Fin l) := {g : Q.D // Q.restriction g = F.outgoing j}

def read (w : F.Marked hn j M) : Q.Fibre j :=
  (F.shield j).readFibre (ρ := M.q) hn (zero_lt_one.trans_le e.scale.lower)
    M.divides Q.proj Q.restriction Q.reads F.good w

theorem signed [Nonempty (F.Marked hn j M)] (budget : Budget L m U x C i)
    (ha : Ample U (2*C^2) i) (f : Q.Fibre j → ℝ) (hf : ∀ g, |f g| ≤ 1) :
    |(𝔼 w : F.Marked hn j M, f (Q.read w)) - 𝔼 g, f g| ≤ 2 * tolerance L i := by
  have hu := zero_lt_one.trans_le e.scale.lower
  have d := (F.shield j).avoid
  have hq := budget.restored hu ha d Q.contains Q.constant Q.onto Q.exponent
    Q.bound Q.quiet Q.size Q.cap (r.which j)
  have ht := near_project (ρ := M.q) d Q.proj Q.surj Q.divides Q.exponent rfl hq
  exact (F.shield j).signed (ρ := M.q) hn hu M.divides Q.proj Q.restriction
    Q.reads F.good ht f hf

theorem centered [Nonempty (F.Marked hn j M)] (budget : Budget L m U x C i)
    (ha : Ample U (2*C^2) i) (law : MRChecks.Sampling.Law p)
    (b : Q.Fibre j ≃ law.Ω) (t : ZMod p) :
    |𝔼 w : F.Marked hn j M, Phase.test law t (b (Q.read w))| ≤ 2 * tolerance L i := by
  have he := Q.signed (hn := hn) budget ha (fun g => Phase.test law t (b g))
    (fun _ => Phase.unit _ _ _)
  have h : (𝔼 g, Phase.test law t (b g)) = 𝔼 s, Phase.test law t s :=
    Fintype.expect_equiv b _ _ fun _ => rfl
  rwa [h,Phase.zero,sub_zero] at he

end Probe
end Experiment.Axes.Panel
end Sampling
end MRField
#print axioms MRField.Sampling.Experiment.Axes.Panel.Probe.centered
