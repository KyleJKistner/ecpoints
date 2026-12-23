import MRField.Release.QACornerChart

/-!
# Reducing the chart tests to finite-level Kummer tests

The auxiliary functions extending a local cochain to the global group
are arbitrary. In particular no Selmer lift of a local error term is
required. Orthogonality is used at two different levels.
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
open Arith.Local MRScout.UnitLocal
variable {ℓ : ℕ} [Fact ℓ.Prime] (e : qbar →+* Qpbar ℓ)
local notation "A" => localGal (number K) e
local notation "τ" => localMap (k := K) e
local notation "𝓚" => number K
local notation "R" => Coeff.O p t
variable {P₀ P₁ : Submodule (Coeff.O p t) (localGal (number K) e → U)}
    {Q₀ Q₁ : Submodule (Coeff.O p t) (localGal (number K) e → U')}
open MRChecks.Faces

def LocalValues {V : Type} (r : U → V) (C : Submodule R (A → U))
    (test : (G → V) → Prop) :=
  ∀ u ∈ C, ∃ w : G → V, (∀ g, w (τ g) = r (u g)) ∧ test w

def FiniteCup (m : ℕ) (first : (G → level D m) → Prop) (second : (G → level E m) → Prop) :=
  ∀ a b, first a → second b →
    UnitLocal.trivialAt e (Across.archive (Digit.upper (r := m) (n := 0) f H a b))

theorem high_of_finite {first : (G → level D (1+height)) → Prop}
    {second : (G → level E (1+height)) → Prop}
    (finite : FiniteCup (H := H) f e (1+height) first second)
    (left : LocalValues e X.hi P₁ first) (right : LocalValues e Y.hi Q₁ second) :
    X.High f Y e P₁ Q₁ := by
  intro u hu v hv
  obtain ⟨a,ea,ha⟩ := left u hu
  obtain ⟨b,eb,hb⟩ := right v hv
  obtain ⟨w,lw,hw⟩ := finite a b ha hb
  refine ⟨w,lw,fun g t => ?_⟩
  rw [hw]
  change UnitLocal.emb e (Across.send K (pair f (1+height) (a (τ g))
    ((level.action (1+height) H).act (τ g) (b (τ t)))).toMul) = _
  rw [ea,eb]
  rfl

theorem low_of_finite {first : (G → level D 1) → Prop} {second : (G → level E 1) → Prop}
    (finite : FiniteCup (H := H) f e 1 first second)
    (left : LocalValues e X.red P₀ first) (right : LocalValues e Y.red Q₀ second) :
    X.Low f h Y e P₀ Q₀ := by
  intro u hu v hv
  obtain ⟨a,ea,ha⟩ := left u hu
  obtain ⟨b,eb,hb⟩ := right v hv
  obtain ⟨w,lw,hw⟩ := finite a b ha hb
  refine ⟨w,lw,fun g t => ?_⟩
  rw [hw]
  let r := (level.action 1 H).act (τ g) (Y.red (v t))
  change UnitLocal.emb e (Across.send K (pair f 1 (a (τ g))
    ((level.action 1 H).act (τ g) (b (τ t)))).toMul) =
    UnitLocal.emb e (Procyclic.Relative.rootChar p (Residue.value f h (X.red (u g)) r))
  rw [ea,eb,← Across.root (K := K),Residue.value_spec]

end QACorner.Projection
#print axioms QACorner.Projection.high_of_finite
#print axioms QACorner.Projection.low_of_finite
