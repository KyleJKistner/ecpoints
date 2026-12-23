import MRField.Release.QACornerEquations
import MRField.Release.ScoutUnitOff

/-! The whole corrected cocycle is unramified outside the support.
There is no local cocycle or descent assumption on its mixed term. -/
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
open ECPoints.Global.Procyclic

/-- Only the left proper vertex values need to be tested again here.
The old right cocycle and the primitive already descend through GKS S. -/
def Off : Prop :=
  finPlace 𝓚 e ∉ S ∧ ∀ a : A, a.val ∈ inertia ℓ →
    F.Silent (τ a) ∧ F.digit s (τ a) z = 0 ∧
      X.up (X.rep h x) (τ a) = 0 ∧ Y.up (Y.rep (Residue.dual_exponent f h) y) (τ a) = 0

theorem by_inertia (outside : finPlace 𝓚 e ∉ S)
    (formal : ∀ a : A, a.val ∈ inertia ℓ → F.Silent (τ a))
    (slope : ∀ a : A, a.val ∈ inertia ℓ → F.digit s (τ a) z = 0)
    (px : ∀ u ∈ P₁, ∀ a : A, a.val ∈ inertia ℓ → u a = 0)
    (py : ∀ v ∈ Q₁, ∀ a : A, a.val ∈ inertia ℓ → v a = 0)
    (lx : X.localLift τ P₁ (X.rep h x)) (ly : Y.localLift τ Q₁ (Y.rep (Residue.dual_exponent f h) y)) :
    X.Off f h Y S x y e := by
  obtain ⟨u,hu,eu,_⟩ := lx
  obtain ⟨v,hv,ev,_⟩ := ly
  refine ⟨outside,fun a ha => ⟨formal a ha,slope a ha,?_,?_⟩⟩
  · rw [eu,px u hu a ha,map_zero]
  · rw [ev,py v hv a ha,map_zero]

theorem unramified (d : X.Source f h Y S) (off : X.Off f h Y S x y e) :
    UnitLocal.unramified e Z := by
  let := AddCommGroup.zmodModule h
  let := AddCommGroup.zmodModule (Residue.dual_exponent f h)
  let := action (level.action 1 L)
  let := action (level.action (1+height) L)
  let := action (level.action 1 H)
  let := action (level.action (1+height) H)
  let := Digit.scale χ
  let b := X.oldPrimitive f h Y S
  have prim := X.source_old f h Y S d J (Subset.refl J)
  have qy : Quiet S Y.levels.oldVector := d.unramifiedY
  have same (g u : A) (r : localDegree 𝓚 e g = localDegree 𝓚 e u) :
      X.levels.Inactive Y.levels (X.rep h x) (Y.rep (Residue.dual_exponent f h) y) b ((τ g)⁻¹ * τ u) := by
    have ha : (g⁻¹*u).val ∈ inertia ℓ :=
      (localDegree_eq_one 𝓚 e).mp (by rw [map_mul,map_inv,r,inv_mul_cancel])
    rw [← map_inv,← map_mul]
    obtain ⟨data,sl,lx,ly⟩ := off.2 _ ha
    refine ⟨data,lx,ly,qy e off.1 _ ha,prim.quiet e off.1 _ ha,sl,?_⟩
    intro a
    change quotientTate S p d.support.away (restrictGroup S (τ (g⁻¹*u))) * a = a
    rw [omitted S e off.1 _ ha,map_one,one_mul]
  intro g u t v hg ht
  have prod := same (g*t) (u*v) (by rw [map_mul,map_mul,hg,ht])
  rw [map_mul,map_mul] at prod
  obtain ⟨eδ,ey,ec⟩ := X.levels.invariant Y.levels B x.cross y.cross prim.solves
    (same g u hg) (same t v ht) prod
  change X.delta (X.rep h x) (τ u) = X.delta (X.rep h x) (τ g) at eδ
  change (level.action (1+height) H).act (τ u) (Y.up (Y.rep (Residue.dual_exponent f h) y) (τ v)) =
    (level.action (1+height) H).act (τ g) (Y.up (Y.rep (Residue.dual_exponent f h) y) (τ t)) at ey
  change b₂ (τ u) (τ v) = b₂ (τ g) (τ t) at ec
  change Across.send K (Digit.corrected f H δ y₁ b₂ (τ g) (τ t)) =
    Across.send K (Digit.corrected f H δ y₁ b₂ (τ u) (τ v))
  rw [Digit.corrected,Digit.corrected,eδ,ey,ec]

end QACorner.Projection
#print axioms QACorner.Projection.by_inertia
#print axioms QACorner.Projection.unramified
