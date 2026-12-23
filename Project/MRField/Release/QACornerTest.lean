import MRField.Release.QACornerChart
import MRField.Release.QACornerNormalize
import MRField.Release.ScoutMarkSplit

/-!
# The difference at either distinguished place

The two residual products have opposite order of the variable sets.
They have separate continuous unit boundaries. We also give the
difference in exactly the orientation required by Orientation.compare.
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

def Excess : Prop :=
  Site.negligible 𝓚 e (fun g w => X.term f h Y e J {z} g w - X.mixed f h Y (τ g) (τ w))

theorem test_products (dx : Chart π P₀ P₁ (F.atSite τ) z J)
    (dy : Chart π Q₀ Q₁ (F'.atSite τ) z J) (ha : F'.still s τ)
    (norm : MRChecks.Sites.TestPrime π (F.atSite τ) (F'.atSite τ) z J)
    (low : X.Low f h Y e P₀ Q₀) :
    Site.negligible 𝓚 e (X.term f h Y e J {z}) ∧
    Site.negligible 𝓚 e (fun g w => X.mixed f h Y (τ g) (τ w)) := by
  let := AddCommGroup.zmodModule h
  let := AddCommGroup.zmodModule (Residue.dual_exponent f h)
  let := action (level.action 1 L)
  let := action (level.action (1+height) L)
  let := action (level.action 1 H)
  let := action (level.action (1+height) H)
  exact X.levels.test_products Y.levels B τ (boundaries (k := K) e p) dx dy ha norm
    (X.orth f h Y e low)

theorem difference (dx : Chart π P₀ P₁ (F.atSite τ) z J)
    (dy : Chart π Q₀ Q₁ (F'.atSite τ) z J) (ha : F'.still s τ)
    (norm : MRChecks.Sites.TestPrime π (F.atSite τ) (F'.atSite τ) z J)
    (low : X.Low f h Y e P₀ Q₀) : X.Excess f h Y e := by
  obtain ⟨u,v⟩ := X.test_products f h Y e dx dy ha norm low
  exact (boundaries (k := K) e p).sub_mem
    (show X.term f h Y e J {z} ∈ boundaries (k := K) e p from u)
    (show (fun g w => X.mixed f h Y (τ g) (τ w)) ∈ boundaries (k := K) e p from v)

/-- All the cochain-comparison inputs at a test prime, together with
raw vanishing of every coefficient of the old cup. -/
structure Test : Prop where
  chart : Digit.Chart f h H δ y₁ e (X.term f h Y e J {z})
  excess : X.Excess f h Y e
  zero : ∀ I ⊆ J, ∀ g w, X.oldPair f h Y I (τ g) (τ w) = 0

theorem test (dx : Chart π P₀ P₁ (F.atSite τ) z J)
    (dy : Chart π Q₀ Q₁ (F'.atSite τ) z J) (ha : F'.still s τ)
    (norm : MRChecks.Sites.TestPrime π (F.atSite τ) (F'.atSite τ) z J)
    (low : X.Low f h Y e P₀ Q₀) (high : X.High f Y e P₁ Q₁)
    (lx : X.localLift τ P₁ (X.rep h x)) (ly : Y.localLift τ Q₁ (Y.rep (Residue.dual_exponent f h) y)) :
    X.Test f h Y x y e := by
  let := AddCommGroup.zmodModule h
  let := AddCommGroup.zmodModule (Residue.dual_exponent f h)
  let := action (level.action 1 L)
  let := action (level.action (1+height) L)
  let := action (level.action 1 H)
  let := action (level.action (1+height) H)
  exact ⟨X.chart f h Y x y e dx dy rfl low high lx ly,
    X.difference f h Y e dx dy ha norm low,
    X.levels.test_zero Y.levels B τ dx dy ha⟩

theorem anchor (dx : Chart π P₀ P₁ (F.atSite τ) z J)
    (dy : Chart π Q₀ Q₁ (F'.atSite τ) z J) (ha : F'.still s τ)
    (a : A) (rx : Rotation π a P₀) (ry : Rotation π a Q₀)
    (hx : F.OldSilent (τ a)) (hy : F'.OldSilent (τ a))
    (low : X.Low f h Y e P₀ Q₀) (high : X.High f Y e P₁ Q₁)
    (lx : X.localLift τ P₁ (X.rep h x)) (ly : Y.localLift τ Q₁ (Y.rep (Residue.dual_exponent f h) y)) :
    X.Test f h Y x y e :=
  X.test f h Y x y e dx dy ha (anchor_prime τ dx dy rx ry hx hy) low high lx ly

open MRChecks.Interpolation MRChecks.Power in
theorem fresh (dx : Chart π P₀ P₁ (F.atSite τ) z J)
    (dy : Chart π Q₀ Q₁ (F'.atSite τ) z J) (ha : F'.still s τ)
    (a : A) (rx : Rotation π a P₁) (ry : Rotation π a Q₁)
    (hx : eval π (F.raw (τ a)) {z} ∈ multiples π 2 U)
    (hy : eval π (F'.raw (τ a)) {z} ∈ multiples π 2 U')
    (low : X.Low f h Y e P₀ Q₀) (high : X.High f Y e P₁ Q₁)
    (lx : X.localLift τ P₁ (X.rep h x)) (ly : Y.localLift τ Q₁ (Y.rep (Residue.dual_exponent f h) y)) :
    X.Test f h Y x y e :=
  X.test f h Y x y e dx dy ha (fresh_prime τ dx dy rx ry hx hy) low high lx ly

/-- At a split test place the *same* primitive used in the correction
is additive on the whole decomposition group, including inertia. -/
theorem additive (d : X.Source f h Y S) (test : X.Test f h Y x y e)
    (prime : ¬ℓ ∣ p) {m r : ℕ} (hm : p ∣ m) (card : m*r+1 = resCard 𝓚 e) (g u : A) :
    X.oldPrimitive f h Y S (τ (g*u)) =
      X.oldPrimitive f h Y S (τ g) + X.oldPrimitive f h Y S (τ u) := by
  have fixed : χ (τ g) = 1 := by
    obtain ⟨v,rfl⟩ := hm
    rw [Nat.mul_assoc] at card
    change tateLine 𝓚 p (group K ((group K).symm (resK 𝓚 e g))) = 1
    rw [MulEquiv.apply_symm_apply]
    exact Mark.fixed e prime card g
  have a := (X.primitive f h Y S d).2.2.2.2 (τ g) (τ u)
  rw [test.zero J (Subset.refl J),fixed,one_mul,sub_add_eq_add_sub,sub_eq_zero] at a
  rw [map_mul]
  exact a.symm.trans (add_comm _ _)

end QACorner.Projection
#print axioms QACorner.Projection.test_products
#print axioms QACorner.Projection.difference
#print axioms QACorner.Projection.anchor
#print axioms QACorner.Projection.fresh
#print axioms QACorner.Projection.additive
