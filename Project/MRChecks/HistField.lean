import MRChecks.Layout
import MRChecks.FieldTest

/-!
# Constructing the group model on the actual selected spaces

The retained data give recorded cochains, scalar counts and the
identification of the observed joint span on each history. The two
inertia lists, coefficient spaces, evaluation and sign are fixed by
the plan, for the full collection of histories.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.HistField
open MRChecks.Layout MRChecks.Fresh MRChecks.Directions MRChecks.Masked
open MRChecks.Sampling MRChecks.Prime MRChecks.Fourier Submodule
open scoped BigOperators

variable {p k : ℕ} [Fact p.Prime] {L : Type} (P : Plan p k L)

structure History where
  G : Type
  H : Type
  C : Type
  [g : Group G]
  [h : Group H]
  [c : CommGroup C]
  φ : G →* H
  κ : φ.ker →* C
  r : C
  [ff : Fintype (Fresh.Fiber φ κ r)]
  F : G → Vector P
  τ : Cell P.s.pads Bool → Fin k → G
  sheets : Cell P.s.pads Bool → Cell P.s.cells Bool → Sheet G P.J (β P)
  old : ∀ a b, Old P.s F τ a b (sheets a b)
  stop : ∀ u i, φ (τ u i) = 1
  i : Cell P.s.pads Bool
  j : Cell P.s.cells Bool
  score : Fresh.Fiber φ κ r → ℝ
  bounded : ∀ s, |score s| ≤ 1
  other : ∀ u v, (∀ a b, (a,b) ≠ (i,j) →
    phase P.s φ κ r sheets u a b = phase P.s φ κ r sheets v a b) → score u = score v

attribute [instance] History.g History.h History.c History.ff
variable {P} (T : History P)

abbrev Fiber := Fresh.Fiber T.φ T.κ T.r

def spanRecord : Observation P := span (ZMod p) (Set.range T.F)

def label (z : Fiber T) := phase P.s T.φ T.κ T.r T.sheets z T.i T.j

variable {u : Scored.Table k L} {E : Set (Observation P)} (det : wins P u)
    (rule : ∀ K ∈ E, Joint.isolates (U P u) K)

def chart (matchRecord : spanRecord T ∈ E) : FieldTest.Chart p where
  ι := Fin k
  Label := Bool
  V := P.V
  W := P.W
  G := T.G
  H := T.H
  C := T.C
  φ := T.φ
  κ := T.κ
  r := T.r
  J := P.J
  split := P.s
  β := β P
  D := D P
  orient := oriented P
  F := T.F
  τ := T.τ
  sheets := T.sheets
  old := T.old
  stop := T.stop
  U := U P u
  independent := rule _ matchRecord
  positive := det
  i := T.i
  j := T.j
  score := T.score
  bounded := T.bounded
  other := T.other

structure Sample (P : Plan p k L) (E : Set (Observation P)) (d n : ℕ)
    [NeZero n] (A a c t x r δ : ℝ) where
  trial : Trial p
  size : trial.dirs.length = d
  corr : correlation trial = x
  I : Type
  [fi : Fintype I]
  data : I → History P
  matchRecord : ∀ i, spanRecord (data i) ∈ E
  Q : I → Type
  [fQ : ∀ i, Fintype (Q i)]
  [dQ : ∀ i, DecidableEq (Q i)]
  w : I → ℝ
  ok : ∀ i, 0 ≤ w i
  mass : (∑ i, w i) ≤ 1
  counts : ∀ i, Counts (Fiber (data i)) (Q i) n A a c t
  [dec : DecidableEq ((i : I) × Fiber (data i))]
  read : Input trial → Option ((i : I) × Fiber (data i))
  actual : ∀ i g, (𝔼 z, if read z = some ⟨i,g⟩ then (1:ℝ) else 0) =
    w i * law (counts i).empirical (counts i).r g
  mark : ∀ z s, read z = some s → trial.label z = label (data s.1) s.2
  score : ∀ z s, read z = some s → trial.residual z = (data s.1).score s.2
  lost : (𝔼 z, |if read z = none then trial.residual z else 0|) ≤ r + δ

attribute [instance] Sample.fi Sample.fQ Sample.dQ Sample.dec
variable {d n : ℕ} [NeZero n] {A a c t x r δ : ℝ}

def certify (S : Sample P E d n A a c t x r δ) : FieldTest.Sample p d n A a c t x r δ where
  trial := S.trial
  size := S.size
  corr := S.corr
  I := S.I
  field := fun i => chart (S.data i) det rule (S.matchRecord i)
  P := S.Q
  w := S.w
  ok := S.ok
  mass := S.mass
  counts := S.counts
  dec := S.dec
  read := S.read
  actual := S.actual
  mark := S.mark
  score := S.score
  lost := S.lost

include rule det in
theorem verified (S : Sample P E d n A a c t x r δ)
    (small : bill A a c t < 1) (paid : bill A a c t ≤ δ) :
    Approximation.FiniteTest p d x r δ :=
  FieldTest.experiment (certify det rule S) small paid

end MRChecks.HistField
#print axioms MRChecks.HistField.verified
