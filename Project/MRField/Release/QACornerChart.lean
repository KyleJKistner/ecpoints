import MRField.Release.QACornerEquations
import MRField.Release.ScoutDigitCompare

/-!
# From local integral conditions to the scout's digit chart

The witnesses for both decompositions are obtained from the same upper
lifts. The residual error is paired with the complementary coefficient
in the lower condition. Neither product is assumed to be a cocycle.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 8200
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

def lowTerm (u : A → U) (v : A → U') (g w : A) : ZMod p :=
  B (X.red (u g)) ((level.action 1 H).act (τ g) (Y.red (v w)))

def highTerm (u : A → U) (v : A → U') (g w : A) : qbarˣ :=
  Across.send K (pair f (1+height) (X.hi (u g)) ((level.action (1+height) H).act (τ g)
    (Y.hi (v w)))).toMul

def Low (P₀ : Submodule R (A → U)) (Q₀ : Submodule R (A → U')) :=
  ∀ u ∈ P₀, ∀ v ∈ Q₀, Site.negligible 𝓚 e (X.lowTerm f h Y e u v)

def High (P₁ : Submodule R (A → U)) (Q₁ : Submodule R (A → U')) :=
  ∀ u ∈ P₁, ∀ v ∈ Q₁, Site.clears 𝓚 e (X.highTerm f Y e u v)

abbrev term (I I' : Finset ι) := X.lowTerm f h Y e (F.atSite τ I) (F'.atSite τ I')

theorem orth (low : X.Low f h Y e P₀ Q₀) :
    letI := AddCommGroup.zmodModule h
    letI := AddCommGroup.zmodModule (Residue.dual_exponent f h)
    letI := action (level.action 1 L)
    letI := action (level.action (1+height) L)
    letI := action (level.action 1 H)
    letI := action (level.action (1+height) H)
    X.levels.Orth Y.levels B τ (boundaries (k := K) e p) P₀ Q₀ :=
  low

theorem high_finite (high : X.High f Y e P₁ Q₁)
    (ly : Y.localLift τ Q₁ (Y.rep (Residue.dual_exponent f h) y)) {u : A → U} (hu : u ∈ P₁) :
    Site.clears 𝓚 e (Digit.finiteTerm (r := 1) (n := #J+1) f H y₁ e (X.hi ∘ u)) := by
  obtain ⟨v,hv,eq,_⟩ := ly
  have c : Digit.finiteTerm (r := 1) (n := #J+1) f H y₁ e (X.hi ∘ u) =
      X.highTerm f Y e u v := by
    funext g w
    change Across.send K (pair f (1+height) (X.hi (u g)) ((level.action (1+height) H).act (τ g)
      (Y.up (Y.rep (Residue.dual_exponent f h) y) (τ w)))).toMul = _
    rw [eq]
    rfl
  rw [c]
  exact high _ hu _ hv

theorem chart {i : ι} {I : Finset ι}
    (dx : Chart π P₀ P₁ (F.atSite τ) i I) (dy : Chart π Q₀ Q₁ (F'.atSite τ) i I)
    (set : insert i I = insert z J) (low : X.Low f h Y e P₀ Q₀)
    (high : X.High f Y e P₁ Q₁)
    (lx : X.localLift τ P₁ (X.rep h x)) (ly : Y.localLift τ Q₁ (Y.rep (Residue.dual_exponent f h) y)) :
    Digit.Chart f h H δ y₁ e (X.term f h Y e I {i}) := by
  obtain ⟨a,ha,ea⟩ := X.left τ dx set lx
  obtain ⟨u,hu,q,eq,er⟩ := Y.right τ dy set ly
  refine ⟨#J,1,X.hi ∘ a,X.hi ∘ F.atSite τ I,q,Y.red ∘ F'.atSite τ {i},Y.red ∘ u,
    rfl,ea,eq,er,?_,?_,rfl⟩
  · exact X.high_finite f h Y y e high ly ha
  · exact low _ (lower dx (Subset.refl I)) _ hu

end QACorner.Projection
#print axioms QACorner.Projection.orth
#print axioms QACorner.Projection.high_finite
#print axioms QACorner.Projection.chart
