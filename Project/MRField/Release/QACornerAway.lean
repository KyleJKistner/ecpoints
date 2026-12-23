import MRField.Release.QACornerChart

/-! At ordinary and fixed places the *entire* corrected cochain
is trivial in local units. The fixed proof uses saturation before
pairing, and the ordinary proof uses equality before quotienting. -/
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

theorem ordinary {i : ι} (hi : i ∈ J)
    (dx : Chart π P₀ P₁ (F.atSite τ) i (insert z (J.erase i)))
    (dy : Chart π Q₀ Q₁ (F'.atSite τ) i (insert z (J.erase i)))
    (ha : F'.onlyAt s τ i) (off : ∀ g, F.digit s (τ g) z = 0)
    (low : X.Low f h Y e P₀ Q₀) (high : X.High f Y e P₁ Q₁)
    (lx : X.localLift τ P₁ (X.rep h x)) (ly : Y.localLift τ Q₁ (Y.rep (Residue.dual_exponent f h) y)) :
    AnyPlace.zeroAt (finPlace 𝓚 e) Z := by
  let := AddCommGroup.zmodModule h
  let := AddCommGroup.zmodModule (Residue.dual_exponent f h)
  let := action (level.action 1 L)
  let := action (level.action (1+height) L)
  let := action (level.action 1 H)
  let := action (level.action (1+height) H)
  have eq : (fun g w => b₂ (τ g) (τ w)) = X.term f h Y e (insert z (J.erase i)) {i} := by
    funext g w
    rw [correction,off,zero_mul,sub_zero]
    exact X.levels.ordinary Y.levels B τ hi dx dy ha g w
  have hx := X.chart f h Y x y e dx dy (by rw [insert_comm i z,insert_erase hi]) low high lx ly
  rw [← eq] at hx
  exact Digit.ordinary f h H δ y₁ b₂ e hx

theorem fixed_high (dx : F.fixed τ P₁) (high : X.High f Y e P₁ Q₁)
    (lx : X.localLift τ P₁ (X.rep h x)) (ly : Y.localLift τ Q₁ (Y.rep (Residue.dual_exponent f h) y)) :
    UnitLocal.trivialAt e (Across.archive (Digit.upper (r := 1) (n := #J+1) f H δ y₁)) := by
  obtain ⟨u,hu,eu⟩ := X.fixed_left τ dx lx
  obtain ⟨b,lb,eb⟩ := X.high_finite f h Y y e high ly hu
  refine ⟨b,lb,?_⟩
  intro g w
  rw [eb]
  change UnitLocal.emb e (Across.send K (pair f (1+height) (X.hi (u g))
    ((level.action (1+height) H).act (τ g) (y₁ (τ w)))).toMul) = _
  rw [← eu]
  rfl

theorem fixed (dx : F.fixed τ P₁) (dy : F'.fixed τ Q₁)
    (ha : F'.still s τ) (off : ∀ g, F.digit s (τ g) z = 0)
    (low : X.Low f h Y e P₁ Q₁) (high : X.High f Y e P₁ Q₁)
    (lx : X.localLift τ P₁ (X.rep h x)) (ly : Y.localLift τ Q₁ (Y.rep (Residue.dual_exponent f h) y)) :
    AnyPlace.zeroAt (finPlace 𝓚 e) Z := by
  let := AddCommGroup.zmodModule h
  let := AddCommGroup.zmodModule (Residue.dual_exponent f h)
  let := action (level.action 1 L)
  let := action (level.action (1+height) L)
  let := action (level.action 1 H)
  let := action (level.action (1+height) H)
  have eq : (fun g w => b₂ (τ g) (τ w)) = (fun g w => X.mixed f h Y (τ g) (τ w)) := by
    funext g w
    rw [correction,off,zero_mul,sub_zero]
  have a : Site.negligible 𝓚 e (fun g w => b₂ (τ g) (τ w)) := by
    rw [eq]
    exact X.levels.fixed_derivative Y.levels B τ (boundaries (k := K) e p)
      dx dy ha (X.orth f h Y e low)
  exact Digit.fixed_place (r := 1) (n := #J+1) f H δ y₁ b₂ e
    (X.fixed_high f h Y x y e dx high lx ly) a

end QACorner.Projection
#print axioms QACorner.Projection.ordinary
#print axioms QACorner.Projection.fixed_high
#print axioms QACorner.Projection.fixed
