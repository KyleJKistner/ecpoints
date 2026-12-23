import MRField.Release.QAInterpMixedPlaces

/-! The mixed tests and the residual action off the actual face support.
No restriction on switch Frobenius values is used at these primes. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6400
namespace QAInterp.Cut
open MRField MRField.Sampling MRField.Orbit MRChecks.Power MRChecks.Raw
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT Local NumberField Finset
open scoped Classical
open Primes Ray Auxiliary Primes.Cells Experiment.Axes.Panel

variable {k : Type} [Field k] [NumberField k] {p m t l M n d q h₀ b₀ : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} {F : r.Panel e.event}
  {j : Fin l} {ht : t ≤ m}
  {Y : F.Matrix M} {u v : Fin l → Fin M} {J' : Finset (Fin l)} {side : Bool}
  {V : Type} [AddCommGroup V] [Module (Coeff.O p t) V]
  {ρ : SAV.GK k →* Module.End (Coeff.O p t) V}
  {z : Finset (Fin l) → SAV.GK k → V} {shift : V}

variable {T : Cut (matrixGrid F j ht Y) u v side ρ z shift j J'}
  {inc : V →ₗ[Coeff.O p t] Trace A p t} (onT : T.OnTrace inc)
  (same : ∀ S ⊂ insert j J', F.color (F.corner Y (QAInterp.vertex u v S)) =
    F.color (F.corner Y (QAInterp.vertex u v ∅)))
local notation "π" => Coeff.pi p t
local notation "D" => insert j J'
local notation "G₀" => matrixGrid F j ht Y
local notation "X" => shifted G₀ u v (actSign p t side) ρ z shift
variable {P : Type} [AddCommGroup P] [Module (Coeff.O p t) P]
    (reserve : bad A p ⊆ s.S)
    {sub : P →ₗ[Coeff.O p t] V} (inj : Function.Injective sub)
    {ρ' : SAV.GK k →* Module.End (Coeff.O p t) P}
variable {Z : QACorner.Facets (Coeff.pi p t) j J' (SAV.GK k) P}
  (R : T.Realizes sub ρ' h₀ Z)
open MRChecks.Interpolation
local notation "φ" => atVertex G₀ u v side
local notation "S₀" => faceSites F Y u v ∅
local notation "K₀" => Arch.number k

variable (large : exceptions A p ⊆ s.S)
  (good : ∀ w ∉ s.S, QACorner.Good.sound A p w.resPrime)
local notation "sites" => S₀ D
local notation "ψ" => φ D

include large good in
theorem clean : Mixed.Clean A ψ sites := by
  intro w hw
  have ex : w ∉ s.S := fun h => hw (.inl (.inl h))
  refine ⟨fun h => ex (large h),good w ex,?_⟩
  exact unused_action (F := F) (j := j) (ht := ht) (u := u) (v := v) (Y := Y)
    (J' := J') (side := side) (pointAt w) (by rwa [finPlace_pointAt]) D (Finset.Subset.refl _)

open MRScout.Lattice
variable {N : Type} [AddCommGroup N] {E : AddMonoid.End N}
    {β : DiscreteAction (SAV.GK k) N}
    (scale : Scale (Primary.operator p (Change.D A p t k)) E b₀)
    (read : QACorner.Readings (Coeff.pi p t) P E)
    (hc : IsLocallyConstant (atVertex (matrixGrid F j ht Y) u v side (insert j J')))
    (act : Carries scale (Primary.action p (Change.model A (atVertex (matrixGrid F j ht Y) u v side (insert j J')) hc)) β)
    (st : β.stable E)
    (w : Site k) (hw : w ∉ faceSites F Y u v ∅ (insert j J'))
local notation "ι" => pointAt w
local notation "τ" => QACorner.localMap (k := k) (pointAt w)
local notation "r₀" => QACorner.residue p t

include R onT inj reserve hw in
theorem Realizes.off : QACorner.Projection.Unused ι Z
    (Mixed.tests A ψ hc scale read sites (QACorner.standard w)) := by
  rw [Mixed.outside _ _ _ _ _ _ _ (by rwa [QACorner.Point.standard_place])]
  exact R.unused onT reserve inj ι (by rwa [finPlace_pointAt])

include R hw in
theorem Realizes.off_digit (i : Fin l) (hi : i ∈ D)
    (g : localGal K₀ ι) (hg : g ∈ inertiaSet k ι) :
    Z.digit r₀ (τ g) i = 0 := by
  rw [QACorner.Facets.digit,R.unused_slope ι (by rwa [finPlace_pointAt]) i hi g hg,map_zero]

include R hw act reserve in
theorem Realizes.off_split : QACorner.Projection.Split ι Z st := by
  intro g hg
  refine ⟨fun i hi => R.off_digit w hw i (mem_insert_of_mem hi) g hg,?_⟩
  intro z₁
  have safe : Safe A p w.resPrime :=
    safe_out A (w := w) (fun h => hw (.inl (.inl (reserve h))))
  have hq : Quiet A p (τ g) := safe ι _ (by
    change Arch.group k ((Arch.group k).symm (resK K₀ ι g)) ∈ _
    rw [MulEquiv.apply_symm_apply]
    exact ⟨g,hg,rfl⟩)
  have off : ψ (τ g) = 1 :=
    unused_action (F := F) (j := j) (ht := ht) (u := u) (v := v) (Y := Y)
      (J' := J') (side := side) ι (by rwa [finPlace_pointAt]) D (Finset.Subset.refl _) g hg
  exact Subtype.ext (Mixed.fixed A ψ hc scale act _ hq off z₁.val)

end QAInterp.Cut
#print axioms QAInterp.Cut.clean
#print axioms QAInterp.Cut.Realizes.off
#print axioms QAInterp.Cut.Realizes.off_digit
#print axioms QAInterp.Cut.Realizes.off_split
