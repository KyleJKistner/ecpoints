import MRField.Release.ScoutHostProject
import MRField.SiteSupport

/-!
# Use the very same marking for all tests on a panel

The joint group is already an image. Its surjectivity suffices for a
single choice of local embedding. Projected tests inherit that embedding.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8800
namespace MRScout.Orientation
open MRField OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter Topology Function
open scoped Classical
open MRScout.Orient
open MRField.Auxiliary Local Place Finset IntermediateField MRField.Frobenius
open MRField.Ray MRField.Primes Prime.PIT
open MRField.Primes.Cells MRField.Sites MRField.Euler MRField.Symbols
open MRField.Sampling MRField.Sampling.Experiment MRField.Sampling.Experiment.Axes
open MRField.Sampling.Experiment.Axes.Panel
open ECPoints.Global ECPoints.Global.Cyclic ECPoints.Global.Procyclic
open Selmer Selmer.Primitive Selmer.Bar Selmer.ScalarRealization Multiplicative
variable {k : Type} [Field k] [NumberField k] {L : IntermediateField ℚ ℂ}
    [NumberField L] {h : Arch.number k ≤ L} {n : ℕ} [NeZero n] {s : Setup h n}
    {A : Type} {c : Atom (Arch.number k) n → A}
    {a b U ε : ℝ} {x i J : ℕ} {E : Character k → Prop}
    {l : ℕ} {e : Experiment s c E x U a b i J ε} {r : e.Axes l}
    {P : e.Vector → Prop} {F : r.Panel P} {hn : 1 < n} {j : Fin l} {M : Menu L n}
    {m : ℕ} {C : ℝ} {p : ℕ} [Fact p.Prime]
local notation "K" => Arch.number k

omit [NumberField L] in
theorem joint_onto {Z : Type} [Fintype Z] {Y : Z → Type}
    [∀ z, Group (Y z)] [∀ z, Fintype (Y z)] (f : ∀ z, GK L →* Y z)
    (d : Z → ℕ) [∀ z, NeZero (d z)] :
    Surjective (Menu.joint (n := n) f d).q :=
  MonoidHom.rangeRestrict_surjective _

variable (w : F.Marked hn j M)

def sample := traceOf M.q (F.shield j).avoid w.val

abbrev Chosen (w : F.Marked hn j M) (p : ℕ) :=
  Selection s M.q M.divides p (F.prime (F.unmark hn j M w))
    (r.each (F.unmark hn j M w)) (sample w) w.val.1.val.val

omit [Fact p.Prime] in
theorem choose_once (hp : p ∣ n) (sur : Surjective M.q) : Nonempty (Chosen w p) :=
  select (F.shield j) hn (zero_lt_one.trans_le e.scale.lower) M.divides w.val hp
    (show w.val.2.2.1 ∈ M.q.range from sur _)

theorem project_row (T : Panel.Probe F M m C) :
    T.proj (sample w) = (T.read w).val := rfl

variable (T : Panel.Probe F M m C) (S : Chosen w p)

def smaller :
    Selection s (T.proj.comp M.q) M.divides p (F.prime (F.unmark hn j M w))
      (r.each (F.unmark hn j M w)) (T.read w).val w.val.1.val.val :=
  S.project T.proj

omit [Fact p.Prime] in
theorem same_point : (smaller w T S).point = S.point := rfl

theorem test_powers (f : T.D → ZMod p) (hf : OnPowers f (T.read w).val) :
    OnPowers f ((T.proj.comp M.q) (smaller w T S).τ) :=
  (smaller w T S).powers f hf fun z =>
    orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one (T.exponent z)).trans T.divides)

end MRScout.Orientation
#print axioms MRScout.Orientation.joint_onto
#print axioms MRScout.Orientation.choose_once
#print axioms MRScout.Orientation.project_row
#print axioms MRScout.Orientation.same_point
#print axioms MRScout.Orientation.test_powers

