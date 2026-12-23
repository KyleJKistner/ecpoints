import MRChecks.Prime

/-!
# Finite histories with a cochain definition of each model law

A chart includes the cochains, the two nested inertia strings, the
abelian constraints and the residual value functions on the slots.
Only the coordinate singled out as the label cannot occur in the score.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.FieldTest
open MRChecks.Fresh MRChecks.Directions MRChecks.Sampling MRChecks.Masked
open MRChecks.Prime MRChecks.Fourier Submodule
open scoped BigOperators

structure Chart (p : ℕ) [Fact p.Prime] where
  ι : Type
  [di : DecidableEq ι]
  Label : Type
  [dl : DecidableEq Label]
  [fl : Fintype Label]
  V : Type
  W : Type
  [av : AddCommGroup V]
  [aw : AddCommGroup W]
  [mv : Module (ZMod p) V]
  [mw : Module (ZMod p) W]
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
  J : Finset ι
  split : Split J
  β : V →+ W →+ ZMod p
  D : (V × W) →ₗ[ZMod p] (V × W) →ₗ[ZMod p] ZMod p
  orient : Oriented split β D
  F : G → Slot ι Label → V × W
  τ : Cell split.pads Label → ι → G
  sheets : Cell split.pads Label → Cell split.cells Label → Sheet G J β
  old : ∀ a b, Old split F τ a b (sheets a b)
  stop : ∀ u i, φ (τ u i) = 1
  U : Slot ι Label → Submodule (ZMod p) (V × W)
  independent : Joint.isolates U (span (ZMod p) (Set.range F))
  positive : ∀ b : Cell split.cells Label, ∃ j : Directions.Part split.cells,
    ∃ x ∈ U (left b j), ∃ y ∈ U (right b j), D x y ≠ 0
  i : Cell split.pads Label
  j : Cell split.cells Label
  score : Fresh.Fiber φ κ r → ℝ
  bounded : ∀ s, |score s| ≤ 1
  other : ∀ u v, (∀ a b, (a,b) ≠ (i,j) →
    phase split φ κ r sheets u a b = phase split φ κ r sheets v a b) → score u = score v

attribute [instance] Chart.di Chart.dl Chart.fl Chart.av Chart.aw Chart.mv Chart.mw
  Chart.g Chart.h Chart.c Chart.ff
variable {p : ℕ} [Fact p.Prime] (T : Chart p)

def chartLaw (w : ℝ) : Law p := Sampling.group
  (phase T.split T.φ T.κ T.r T.sheets) T.i T.j
  (w/(Fintype.card (Fresh.Fiber T.φ T.κ T.r) : ℝ))
  T.score T.bounded T.other
  (Fresh.full T.split T.F T.τ T.φ T.κ T.r T.sheets T.U T.old T.orient
    T.stop T.independent T.positive)

structure Sample (p d n : ℕ) [Fact p.Prime] [NeZero n] (A a c t x r δ : ℝ) where
  trial : Trial p
  size : trial.dirs.length = d
  corr : correlation trial = x
  I : Type
  [fi : Fintype I]
  field : I → Chart p
  P : I → Type
  [fP : ∀ i, Fintype (P i)]
  [dP : ∀ i, DecidableEq (P i)]
  w : I → ℝ
  ok : ∀ i, 0 ≤ w i
  mass : (∑ i, w i) ≤ 1
  counts : ∀ i, Counts (chartLaw (field i) (w i)).Ω (P i) n A a c t
  [dec : DecidableEq (mixture (fun i => chartLaw (field i) (w i))).Ω]
  read : Input trial → Option (mixture (fun i => chartLaw (field i) (w i))).Ω
  actual : ∀ i g, frequency trial (mixture (fun j => chartLaw (field j) (w j))) read ⟨i,g⟩ =
    w i * law (counts i).empirical (counts i).r g
  mark : ∀ z s, read z = some s → trial.label z =
    (mixture (fun i => chartLaw (field i) (w i))).label s
  score : ∀ z s, read z = some s → trial.residual z =
    (mixture (fun i => chartLaw (field i) (w i))).score s
  lost : (𝔼 z, |discard trial (mixture (fun i => chartLaw (field i) (w i))) read z|) ≤ r + δ

attribute [instance] Sample.fi Sample.fP Sample.dP Sample.dec
variable {d n : ℕ} [NeZero n] {A a c t x r δ : ℝ}

theorem experiment (S : Sample p d n A a c t x r δ)
    (small : bill A a c t < 1) (paid : bill A a c t ≤ δ) :
    Approximation.FiniteTest p d x r δ := by
  refine (congrArg₂ (fun i y => Approximation.FiniteTest p i y r δ) S.size S.corr).mp ?_
  exact Prime.experiment S.trial (fun i => chartLaw (S.field i) (S.w i)) S.read
    S.P S.w S.ok S.mass S.counts small paid S.actual (fun _ _ => rfl)
    S.mark S.score r S.lost

open Filter

theorem limit {X : Type} {f : Filter X} {t x r : X → ℝ}
    (tt : Tendsto t f atTop) (ha : 0 < a) (hc : 0 < c) (hd : 0 < δ)
    (supply : ∀ᶠ y in f, Nonempty (Sample p d n A a c (t y) (x y) (r y) δ)) :
    ∀ᶠ y in f, Approximation.FiniteTest p d (x y) (r y) δ := by
  filter_upwards [supply,tt.eventually (eventually_small A _ _ ha hc hd)] with y h cost
  exact experiment h.some cost.1 cost.2

end MRChecks.FieldTest
#print axioms MRChecks.FieldTest.limit
