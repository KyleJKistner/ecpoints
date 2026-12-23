import MRField.Release.QACornerAway

/-! One set of tests supplies the old local conditions, entry to both
upper lifting problems, and vanishing of the corrected cocycle. -/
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

/-- All places of the old support. At a moving place the two lower
local conditions may differ from the upper ones. -/
inductive Regular (P₁ : Submodule R (A → U)) (Q₁ : Submodule R (A → U')) : Prop where
  | fixed (dx : F.fixed τ P₁) (dy : F'.fixed τ Q₁)
      (quiet : F'.still s τ) (off : ∀ g, F.digit s (τ g) z = 0)
      (low : X.Low f h Y e P₁ Q₁) (high : X.High f Y e P₁ Q₁)
  | changing {i : ι} (hi : i ∈ J)
      {P₀ : Submodule R (A → U)} {Q₀ : Submodule R (A → U')}
      (dx : Chart π P₀ P₁ (F.atSite τ) i (insert z (J.erase i)))
      (dy : Chart π Q₀ Q₁ (F'.atSite τ) i (insert z (J.erase i)))
      (quiet : F'.onlyAt s τ i) (off : ∀ g, F.digit s (τ g) z = 0)
      (low : X.Low f h Y e P₀ Q₀) (high : X.High f Y e P₁ Q₁)

theorem regular_entry (d : X.Regular f h Y e P₁ Q₁) :
    Admissible F τ P₁ ∧ Admissible F' τ Q₁ := by
  cases d with
  | fixed dx dy => exact ⟨.inl dx,.inl dy⟩
  | @changing i hi _ _ dx dy =>
    have c : insert i (insert z (J.erase i)) = insert z J := by
      rw [insert_comm,insert_erase hi]
    exact ⟨.inr ⟨_,_,_,c,dx⟩,.inr ⟨_,_,_,c,dy⟩⟩

theorem regular_old (d : X.Regular f h Y e P₁ Q₁) :
    letI := AddCommGroup.zmodModule h
    letI := AddCommGroup.zmodModule (Residue.dual_exponent f h)
    letI := action (level.action 1 L)
    letI := action (level.action (1+height) L)
    letI := action (level.action 1 H)
    letI := action (level.action (1+height) H)
    X.levels.OldSite Y.levels B τ (boundaries (k := K) e p) := by
  let := AddCommGroup.zmodModule h
  let := AddCommGroup.zmodModule (Residue.dual_exponent f h)
  let := action (level.action 1 L)
  let := action (level.action (1+height) L)
  let := action (level.action 1 H)
  let := action (level.action (1+height) H)
  cases d with
  | fixed dx dy q _ low =>
    exact .fixed (Facets.old_fixed τ dx) (Facets.old_fixed τ dy) q (X.orth f h Y e low)
  | changing _ dx dy q =>
    exact .moving (Facets.old_moving τ dx) (Facets.old_moving τ dy) q

theorem regular_zero (d : X.Regular f h Y e P₁ Q₁)
    (lx : X.localLift τ P₁ (X.rep h x))
    (ly : Y.localLift τ Q₁ (Y.rep (Residue.dual_exponent f h) y)) :
    AnyPlace.zeroAt (finPlace 𝓚 e) Z := by
  cases d with
  | fixed dx dy q off low high =>
    exact X.fixed f h Y S x y e dx dy q off low high lx ly
  | changing hi dx dy q off low high =>
    exact X.ordinary f h Y S x y e hi dx dy q off low high lx ly

open ECPoints.Global.Procyclic in
theorem retained_of_regular
    (d : ∀ v : S, ∃ A₁ A₂, X.Regular f h Y (pointAt v.val) A₁ A₂) :
    X.oldPlaces f h Y S := by
  let := AddCommGroup.zmodModule h
  let := AddCommGroup.zmodModule (Residue.dual_exponent f h)
  let := action (level.action 1 L)
  let := action (level.action (1+height) L)
  let := action (level.action 1 H)
  let := action (level.action (1+height) H)
  intro v
  obtain ⟨_,_,a⟩ := d v
  exact X.regular_old f h Y _ a

end QACorner.Projection
#print axioms QACorner.Projection.regular_entry
#print axioms QACorner.Projection.regular_old
#print axioms QACorner.Projection.regular_zero
#print axioms QACorner.Projection.retained_of_regular
