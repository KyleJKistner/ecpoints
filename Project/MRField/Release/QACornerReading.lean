import MRField.Release.QACornerTest
import MRField.Release.ScoutHostTerm

/-!
# The two probe conditions at a chosen embedding

Use additivity on the actual local group. Passing to the rotated
Frobenius uses no additivity assumption on the probe as a function
on the finite group.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 8500
namespace QACorner.Projection
open Finset
open MRField MRField.Arch MRScout MRScout.Tower MRScout.Reduction MRScout.Scalar
open OAI.NumberTheory.Transcendence Arith Arith.CentralLift ECPoints.Global MRChecks.Cochains
variable {K : Type} [Field K] [NumberField K]
  {M N : Type} [AddCommGroup M] [AddCommGroup N]
  {D : AddMonoid.End M} {E : AddMonoid.End N}
  {c p : ℕ} [Fact p.Prime]
  {P : Family D (Additive (AlgebraicClosure K)ˣ)} (f : Cover P E c)
  (h : ∀ x : level D 1, p • x = 0)
  {α : DiscreteAction (SAV.GK K) M} {β : DiscreteAction (SAV.GK K) N}
  {L : α.stable D} {H : β.stable E}
local notation "G" => SAV.GK K
local notation "χ" => MonoidHom.comp (tateLine (number K) p) (MulEquiv.toMonoidHom (group K))
local notation "σ" => spin (F := K) (L := AlgebraicClosure K)
variable {ι U U' : Type} [DecidableEq ι] {t : ℕ} {z : ι} {J : Finset ι}
    [AddCommGroup U] [Module (Coeff.O p t) U]
    [AddCommGroup U'] [Module (Coeff.O p t) U']
    {F : Facets (Coeff.pi p t) z J (SAV.GK K) U}
    {F' : Facets (Coeff.pi p t) z J (SAV.GK K) U'}
    (X : Projection F L) (Y : Projection F' H)
    (S : Set (FinPlace (number K)))
local notation "π" => Coeff.pi p t
local notation "s" => residue p t
local notation "B" => Residue.add f h
local notation "height" => (#J+1)
variable (x : X.Solution h) (y : Y.Solution (Residue.dual_exponent f h))
local notation "δ" => X.delta (X.rep h x)
local notation "y₁" => Y.up (Y.rep (Residue.dual_exponent f h) y)
local notation "b₂" => X.correction f h Y S
local notation "Z" => Across.archive (Digit.corrected f H δ y₁ b₂)
open Arith.CFT NumberField Filter Topology Function
open MRScout.Orient MRScout.Orientation
open MRField.Auxiliary Arith.Local Arith.Place IntermediateField MRField.Frobenius
open MRField.Ray MRField.Primes Prime.PIT
open MRField.Primes.Cells MRField.Sites MRField.Euler MRField.Symbols
open MRField.Sampling MRField.Sampling.Experiment MRField.Sampling.Experiment.Axes
open MRField.Sampling.Experiment.Axes.Panel
open ECPoints.Global.Cyclic ECPoints.Global.Procyclic
open Selmer Selmer.Primitive Selmer.Bar Selmer.ScalarRealization Multiplicative
open scoped Classical
local notation "𝓚" => number K
variable {K' : IntermediateField ℚ ℂ} [NumberField K'] {incl : number K ≤ K'}
    {n : ℕ} [NeZero n] {setup : Setup incl n}
    {A : Type} {color : Atom (number K) n → A}
    {a b V ε : ℝ} {k i j₀ : ℕ} {evt : Character K → Prop}
    {l : ℕ} {e : Experiment setup color evt k V a b i j₀ ε} {r : e.Axes l}
    {prop : e.Vector → Prop} {panel : r.Panel prop}
    {hn : 1 < n} {j : Fin l} {menu : Menu K' n}
    {m : ℕ} {C : ℝ}

variable (w : panel.Marked hn j menu) (T : Panel.Probe panel menu m C)
    (sel : Chosen w p) (v : T.D → ZMod p)
local notation "τ" => localMap (k := K) sel.point
local notation "old" => X.oldPrimitive f h Y S

/-- The projection identity supplied by the finite history. -/
def Recorded : Prop :=
  ∀ u : GK K', old ((group K).symm (Subgroup.inclusion (GK_antitone incl) u)) =
    v (T.proj (menu.q u))

theorem reading_inertia (d : X.Source f h Y S)
    (desc : X.Recorded f h Y S T v) (out : finPlace 𝓚 sel.point ∉ S) (a₀ : ZMod p) :
    constant_on_inertia w T sel (fun u => a₀ * v u) := by
  refine from_cochain w T sel _ (fun g => a₀ * old g)
    (fun u => congrArg (a₀ * ·) (desc u)) ?_
  intro g t ht
  change a₀ * old (τ (g*t)) = a₀ * old (τ g)
  apply congrArg (a₀ * ·)
  apply Descends.equal S (X.primitive f h Y S d).1
  rw [map_mul,map_mul,omitted S sel.point out t ht,mul_one]

theorem reading_powers (d : X.Source f h Y S)
    (desc : X.Recorded f h Y S T v) (test : X.Test f h Y x y sel.point) (a₀ : ZMod p) :
    OnPowers (fun u => a₀ * v u) (T.read w).val := by
  let Q := (T.proj.comp menu.q).comp (upstairs 𝓚 sel.point sel.full)
  have read (g : localGal 𝓚 sel.point) : old (τ g) = v (Q g) :=
    desc (upstairs 𝓚 sel.point sel.full g)
  have lift : Q (sel.lift ^ sel.power.val.val) = (T.read w).val := by
    rw [map_pow]
    change ((T.proj.comp menu.q) (upstairs 𝓚 sel.point sel.full sel.lift)) ^ _ = _
    rw [sel.above]
    exact (smaller w T sel).rotated
  intro i₀ i₁
  change a₀ * v _ = a₀ * v _ + a₀ * v _
  rw [← lift,← map_pow,← map_pow,← map_pow,pow_add,← read,← read,← read,
    X.additive f h Y S x y _ d test sel.single.prime_to sel.single.multiple
      sel.single.cardinal,mul_add]

end QACorner.Projection
#print axioms QACorner.Projection.reading_inertia
#print axioms QACorner.Projection.reading_powers
