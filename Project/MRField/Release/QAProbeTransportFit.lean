import MRField.Release.QAProbeWorkingTransport
import MRField.Release.QAProbeShapeSource

/-! Coefficient recovery and continuity at the relative precision
for cochains chosen by the stable-lattice normalization. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9000
namespace QAProbe.Native
open MRField MRField.Sampling MRField.Phase QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Layout MRChecks.Directions
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} {F : r.Panel e.event} {Λ : Type} {W : Plan p l Λ}

open Panel
local notation "G₀" => GK (Arch.number k)

open MRChecks.Power MRChecks.Raw
open MRField.Orbit MRScout.Tower
attribute [local instance 5000] pieceAdd pieceModule

open MRScout MRScout.Tower MRScout.Reduction MRScout.Scalar QACorner
open Inflation MRChecks.Interpolation

namespace Transport.Realization
variable {R : Type} [AddCommGroup R] {L : QAProbe.Native.Working A p t R} {E : ByOption F}
    {M n : ℕ} {Y : F.Matrix M} {u v : Fin l → Fin M}
    {j : Fin l} {J' : Finset (Fin l)} {ht : t ≤ m} {side : Bool}
    {B : Transport L} (Z : B.Realization F j ht side E Y u v J' n)
local notation "π" => Coeff.pi p t
local notation "G" => matrixGrid F j ht Y
local notation "D" => insert j J'
local notation "u₀" => F.corner Y u
local notation "v₀" => F.corner Y v
local notation "C₀" => B.column F j ht side

theorem coefficient (g : SAV.GK k) (I : Finset (Fin l)) (hi : I ⊆ D) :
    B.embed (Z.T.cut.raw g I) = π^L.h • L.inc (Z.Z.raw g I) :=
  Z.realization.coeff g I hi

theorem raw_eq (I : Finset (Fin l)) (hi : I ⊂ D) (g : SAV.GK k) :
    (C₀).raw u₀ v₀ I g = π^(#I+L.h) • L.inc (Z.Z.raw g I) := by
  rw [B.grid_raw F j ht side Y u v I,
    (B.pushed F j ht side E Y u v J' Z.T).coefficient I hi,Pi.smul_apply,
    Z.realization.coeff g I (Finset.ssubset_iff_subset_ne.mp hi).1,pow_add π,mul_smul]

include Z in
theorem fit (I : Finset (Fin l)) (hi : I ⊂ D) : (C₀).Fits u₀ v₀ I :=
  fun g => ⟨Z.Z.raw g I,Z.raw_eq I hi g⟩

theorem evaluation (g : SAV.GK k) (I : Finset (Fin l)) (hi : I ⊆ D) :
    B.embed (eval π (Z.T.cut.raw g) I) = π^L.h • L.inc (eval π (Z.Z.raw g) I) :=
  Scaled.evaluation B.embed L.inc D _ _ Z.coefficient g I hi

theorem continuous : Z.Z.continuous := by
  intro H hh q g
  filter_upwards [Z.T.continuous H hh (L.h+(q+B.depth)) g] with g' he
  refine Relative.digits L.P.regular B.embed L.inc L.inj (B.inside_at (le_refl _))
    (le_refl (L.h+(q+B.depth))) he ?_
  have hs := (Finset.ssubset_iff_subset_ne.mp hh).1
  change B.embed (eval π (Z.T.cut.raw g') H - eval π (Z.T.cut.raw g) H) = _
  rw [map_sub,Z.evaluation g' _ hs,Z.evaluation g _ hs,map_sub,smul_sub]

theorem slope (g : SAV.GK k) (i : Fin l) :
    Z.Z.a g i = slopeAt F j ht side u₀ v₀ (Arch.group k g) i := by
  rw [Z.realization.slope_eq,grid_slope,MulEquiv.symm_apply_apply]

theorem slope_continuous (i : Fin l) :
    IsLocallyConstant (fun g => Z.Z.digit (QACorner.residue p t) g i) := by
  simp only [QACorner.Facets.digit,Z.slope]
  exact ((slope_lc F j ht side u₀ v₀ i).comp_continuous
    (Arch.continuous_group k)).comp (QACorner.residue p t)

variable {ρ : DiscreteAction (SAV.GK k) L.M} (sρ : ρ.stable L.δ)
    (top : L.AtVertex F j ht side Y u v J' ρ)

include top in
theorem compatible : L.q.Compatible Z.Z ρ := by
  intro g n y
  rw [Z.realization.slope_eq,Z.realization.base_eq,upper_weight L.ρ Z.T.cut.out]
  exact top g n y

def projection : QACorner.Projection Z.Z sρ := L.q.projection sρ (Z.compatible top)

theorem coeff_eq (I : Finset (Fin l)) (hi : I ⊂ D) (g : SAV.GK k) :
    (C₀).coeff u₀ v₀ (Arch.group k g) I = L.ξ ((Z.projection sρ top).table g I) := by
  rw [Column.coeff,MulEquiv.symm_apply_apply,QACorner.Projection.table,projection,L.q.first]
  exact Column.decode_eq C₀ #I (y := Z.Z.raw g I) (Z.raw_eq I hi g)

theorem quiet (kill : ∀ x : level L.δ 1, p • x = 0) (S : Set (Site k))
    (silent : ∀ g ∈ inertiaSet S, ∀ I ⊆ J',
      (B.column F j ht side).coeff u₀ v₀ g I = 0) : (Z.projection sρ top).oldQuiet kill S := by
  let _ := AddCommGroup.zmodModule kill
  let _ := MRScout.Scalar.action (level.action 1 sρ)
  let _ := MRScout.Scalar.action (level.action (1+(#J'+1)) sρ)
  intro ℓ hl ι hv g hg
  apply QACorner.Poly.ext
  intro I hi
  rw [map_zero]
  refine ((Z.projection sρ top).levels.old_coeff (QACorner.localMap (k := k) ι g) hi).trans ?_
  apply L.ξ.injective
  rw [map_zero]
  have hx := Z.coeff_eq sρ top I (Shape.proper Z.T.cut.out hi) (QACorner.localMap (k := k) ι g)
  have eq : Arch.group k (QACorner.localMap (k := k) ι g) = resK (Arch.number k) ι g :=
    (Arch.group k).apply_symm_apply _
  rw [eq] at hx
  exact hx.symm.trans (silent _ ⟨⟨ℓ,hl.out⟩,ι,hv,g,hg,rfl⟩ I hi)
end Transport.Realization
end QAProbe.Native
#print axioms QAProbe.Native.Transport.Realization.coefficient
#print axioms QAProbe.Native.Transport.Realization.raw_eq
#print axioms QAProbe.Native.Transport.Realization.fit
#print axioms QAProbe.Native.Transport.Realization.evaluation
#print axioms QAProbe.Native.Transport.Realization.continuous
#print axioms QAProbe.Native.Transport.Realization.slope
#print axioms QAProbe.Native.Transport.Realization.slope_continuous
#print axioms QAProbe.Native.Transport.Realization.compatible
#print axioms QAProbe.Native.Transport.Realization.projection
#print axioms QAProbe.Native.Transport.Realization.coeff_eq
#print axioms QAProbe.Native.Transport.Realization.quiet
