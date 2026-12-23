import MRField.Release.QACornerReading
import MRField.Release.ScoutHostCompare

/-!
# From the two test comparisons to the actual marked samples

The same change of coordinates multiplies both entries. It is canceled
only after applying the host orientation theorem.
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

open MRScout.MulBar MRScout.Site MRScout.UnitLocal
section Single
variable (w : panel.Marked hn j menu) (T : Panel.Probe panel menu m C)
    (sel : Chosen w p) (v : T.D → ZMod p)
local notation "τ" => localMap (k := K) sel.point
local notation "old" => X.oldPrimitive f h Y S
variable (η : GK (number K) →* Multiplicative (ZMod p))

theorem at_mark (desc : X.Recorded f h Y S T v) (test : X.Test f h Y x y sel.point)
    (a₀ : ZMod p) (ratio : ∀ g, F.digit s g z = a₀ * (η (group K g)).toAdd) :
    compares sel.point Z (localCup w T sel (fun u => a₀ * v u) η) := by
  refine Orientation.compare (cover := f) (killed := h) (L₁ := H) (b' := b₂)
    w T sel (fun u => a₀ * v u) η (fun g => a₀ * old g) (X.mixed f h Y)
    (X.term f h Y sel.point J {z}) (fun u => congrArg (a₀ * ·) (desc u)) ?_
    test.chart test.excess
  intro g u
  rw [correction,ratio]
  change X.mixed f h Y g u - a₀ * (η (group K g)).toAdd * (χ g * old u) =
    X.mixed f h Y g u - (η (group K g)).toAdd * (χ g * (a₀ * old u))
  ring

end Single

variable {d : ℕ} {Γ : Type} {paint : panel.Vertex → Γ} (D₀ : panel.Rectangle d paint)
    (new base : Fin l → Fin d)
    {m' : ℕ} {C' : ℝ}
    (w₀ w₁ : panel.Marked hn j menu) (S₀ : Chosen w₀ p) (S₁ : Chosen w₁ p)
    (T₀ : Panel.Probe panel menu m C) (T₁ : Panel.Probe panel menu m' C')
    (v₀ : T₀.D → ZMod p) (v₁ : T₁.D → ZMod p)

theorem sample_eq (src : X.Source f h Y S)
    (ne : new j ≠ base j)
    (wbase : panel.unmark hn j menu w₀ = D₀.data j (base j))
    (wnew : panel.unmark hn j menu w₁ = D₀.data j (new j))
    (desc₀ : X.Recorded f h Y S T₀ v₀) (desc₁ : X.Recorded f h Y S T₁ v₁)
    {η : GK (number K) →* Multiplicative (ZMod p)} {lc : LC₁ (𝓝) η}
    (match_char : Match (galCharacter η lc) ((change D₀ new base)^(n/p)))
    (a₀ : ZMod p) (nonzero : a₀ ≠ 0)
    (ratio : ∀ g, F.digit s g z = a₀ * (η (group K g)).toAdd)
    (out₀ : finPlace 𝓚 S₀.point ∉ S) (out₁ : finPlace 𝓚 S₁.point ∉ S)
    (test₀ : X.Test f h Y x y S₀.point) (test₁ : X.Test f h Y x y S₁.point)
    (away : ∀ v, v ≠ D₀.site j (base j) → v ≠ D₀.site j (new j) →
      AnyPlace.zeroAt v Z) :
    v₁ (T₁.read w₁).val = v₀ (T₀.read w₀).val := by
  apply mul_left_cancel₀ nonzero
  exact Orientation.phase D₀ new base w₀ w₁ S₀ S₁ T₀ T₁
    (fun u => a₀ * v₀ u) (fun u => a₀ * v₁ u) (by decide : 0 < 1)
    src.support.odd (X.equations f h Y S x y src) ne wbase wnew match_char
    (X.reading_inertia f h Y S w₀ T₀ S₀ v₀ src desc₀ out₀ a₀)
    (X.reading_inertia f h Y S w₁ T₁ S₁ v₁ src desc₁ out₁ a₀)
    (X.reading_powers f h Y S x y w₀ T₀ S₀ v₀ src desc₀ test₀ a₀)
    (X.reading_powers f h Y S x y w₁ T₁ S₁ v₁ src desc₁ test₁ a₀)
    (X.at_mark f h Y S x y w₀ T₀ S₀ v₀ η desc₀ test₀ a₀ ratio)
    (X.at_mark f h Y S x y w₁ T₁ S₁ v₁ η desc₁ test₁ a₀ ratio)
    (fun v a b => .inl (away v a b))

end QACorner.Projection
#print axioms QACorner.Projection.at_mark
#print axioms QACorner.Projection.sample_eq
