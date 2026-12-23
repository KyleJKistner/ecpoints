import MRField.Release.ScoutHostTerm
import MRField.Release.ScoutDigitPhase

/-!
# The two sampled row entries agree

The local comparison is phrased for the actual change of vertex, and
the two functions can live on different projected history groups.
Neither a power weight nor a choice of sign occurs in the conclusion.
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

variable {d : ℕ} {Γ : Type} {color : F.Vertex → Γ} (B : F.Rectangle d color)
    (new old : Fin l → Fin d)
variable {m' : ℕ} {C' : ℝ}
    (w₀ w₁ : F.Marked hn j M)
    (S₀ : Chosen w₀ p) (S₁ : Chosen w₁ p)
    (T₀ : Panel.Probe F M m C) (T₁ : Panel.Probe F M m' C')
    (f₀ : T₀.D → ZMod p) (f₁ : T₁.D → ZMod p)
    {η : GK (Arch.number k) →* Multiplicative (ZMod p)} {lη : LC₁ (𝓝) η}

open MRScout.Tower MRScout.Reduction MRScout.Scalar MRScout.UnitLocal
open MRChecks.Cochains MRField.Arch Arith.CentralLift
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
  {D : AddMonoid.End X} {E' : AddMonoid.End Y}
  {t c' q : ℕ} {P' : MRScout.Tower.Family D (Additive (AlgebraicClosure k)ˣ)}
  {A' : DiscreteAction (SAV.GK k) X} {B' : DiscreteAction (SAV.GK k) Y}
  {cover : MRScout.Reduction.Cover P' E' c'}
  {killed : ∀ x : level D t, p • x = 0}
  {L₀ : A'.stable D} {L₁ : B'.stable E'}
  {δ : SAV.GK k → level D (t+q)} {y : SAV.GK k → level E' (t+q)}
  {b' : SAV.GK k → SAV.GK k → ZMod p}
local notation "Z" => Across.archive (Digit.corrected cover L₁ δ y b')

theorem phase (ht : 0 < t) (odd : 2 < p) (eqs : Digit.Equations cover killed L₀ L₁ δ y b')
    (hne : new j ≠ old j)
    (hw₀ : F.unmark hn j M w₀ = B.data j (old j))
    (hw₁ : F.unmark hn j M w₁ = B.data j (new j))
    (ma : Match (galCharacter η lη) ((change B new old)^(n/p)))
    (unr₀ : constant_on_inertia w₀ T₀ S₀ f₀) (unr₁ : constant_on_inertia w₁ T₁ S₁ f₁)
    (pow₀ : OnPowers f₀ (T₀.read w₀).val) (pow₁ : OnPowers f₁ (T₁.read w₁).val)
    (cmp₀ : compares S₀.point Z (localCup w₀ T₀ S₀ f₀ η))
    (cmp₁ : compares S₁.point Z (localCup w₁ T₁ S₁ f₁ η))
    (away : ∀ v, v ≠ B.site j (old j) → v ≠ B.site j (new j) →
      AnyPlace.zeroAt v Z ∨ unramified (pointAt v) Z) :
    f₁ (T₁.read w₁).val = f₀ (T₀.read w₀).val := by
  have v₀ : finPlace K S₀.point = B.site j (old j) :=
    S₀.place.trans (congrArg F.prime hw₀)
  have v₁ : finPlace K S₁.point = B.site j (new j) :=
    S₁.place.trans (congrArg F.prime hw₁)
  have ne : finPlace K S₀.point ≠ finPlace K S₁.point := by
    rw [v₀,v₁]
    exact fun e => hne (B.apart j e.symm)
  have h₀ := original w₀ T₀ S₀ f₀ B new old hne hw₀ ma unr₀ pow₀ cmp₀
  have h₁ := fresh w₁ T₁ S₁ f₁ B new old hne hw₁ ma unr₁ pow₁ cmp₁
  apply sub_eq_zero.mp
  exact Digit.phase cover killed L₀ L₁ δ y b' S₀.point S₁.point ht odd eqs ne h₀ h₁
    (fun v hv hv' => away v (fun e => hv (e.trans v₀.symm)) (fun e => hv' (e.trans v₁.symm)))

end MRScout.Orientation
#print axioms MRScout.Orientation.phase

