import MRField.Release.ScoutHostPhase

/-!
# One local comparison in place of two vanishing tests

Only the difference of the two residual terms has to be a boundary.
The old cochain is supplied on the original field, with its descent
on the auxiliary subgroup. The restriction to the sampled embedding
is then automatic.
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

open MRScout.MulBar MRScout.Site MRScout.UnitLocal

theorem adjust {K' : IntermediateField ℚ ℂ} [NumberField K'] {ℓ : ℕ} [Fact ℓ.Prime]
    (ι : qbar →+* Qpbar ℓ) {z : GK K' → GK K' → qbarˣ}
    {v w : localGal K' ι → localGal K' ι → ZMod p}
    (hv : compares ι z v) (hd : negligible K' ι (fun g t => v g t - w g t)) :
    compares ι z w := by
  obtain ⟨a,la,ha⟩ := hv
  obtain ⟨b,lb,hb⟩ := hd
  refine ⟨fun g => a g*b g,la.mul lb,?_⟩
  intro g t
  rw [d_mul,ha,hb]
  beta_reduce
  rw [AddChar.map_sub_eq_div,map_div,div_mul_div_cancel]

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

variable (w : F.Marked hn j M) (T : Panel.Probe F M m C) (S : Chosen w p)
    (f : T.D → ZMod p) (η : GK (Arch.number k) →* Multiplicative (ZMod p))
local notation "π" => resK K (Selection.point S)
local notation "τ" => MonoidHom.comp (MulEquiv.toMonoidHom (MulEquiv.symm (group k)))
  (resK K (Selection.point S))

theorem compare (V : SAV.GK k → ZMod p) (R : SAV.GK k → SAV.GK k → ZMod p)
    (R₀ : localGal K S.point → localGal K S.point → ZMod p)
    (desc : ∀ u : GK L, V ((group k).symm (Subgroup.inclusion (GK_antitone h) u)) =
      f (T.proj (M.q u)))
    (correction : ∀ g u : SAV.GK k, b' g u =
      R g u - (η (group k g)).toAdd * (tateLine K p (group k g) * V u))
    (chart : Digit.Chart cover killed L₁ δ y S.point R₀)
    (excess : negligible K S.point (fun g u => R₀ g u - R (τ g) (τ u))) :
    compares S.point Z (localCup w T S f η) := by
  apply Digit.remove cover L₁ δ y b' S.point (fun g u => R (τ g) (τ u))
  · intro g u
    have val : V (τ u) = f (T.proj (M.q (upstairs K S.point S.full u))) :=
      desc (upstairs K S.point S.full u)
    have cancel : group k (τ g) = π g := (group k).apply_symm_apply _
    rw [correction,cancel,val,localCup]
  · exact adjust S.point (Digit.chart cover killed L₁ δ y S.point R₀ chart) excess

end MRScout.Orientation
#print axioms MRScout.Orientation.adjust
#print axioms MRScout.Orientation.compare

