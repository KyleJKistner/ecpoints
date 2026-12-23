import MRField.Release.QAProbePieceColumn
import MRField.Release.QAInterpGeneratedCut

/-! The same first coefficient is recovered from the finite difference
of the normalized character representatives and from the §6 projection.
This applies also to a smaller lattice, with an extra scale. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6200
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

namespace Working
variable {R : Type} [AddCommGroup R]
    (L : Working A p t R) (F : r.Panel e.event) (j : Fin l) (ht : t ≤ m) (side : Bool)
local notation "π" => Coeff.pi p t

open MRScout.Scalar
variable {M n : ℕ} (E : ByOption F) (Y : F.Matrix M)
    (u v : Fin l → Fin M) (J' : Finset (Fin l))
local notation "G" => matrixGrid F j ht Y
local notation "D" => insert j J'
local notation "u₀" => F.corner Y u
local notation "v₀" => F.corner Y v
local notation "C₀" => L.column F j ht side

structure Realization (n : ℕ) where
  T : PieceTable F j ht E Y u v J' side L.P L.shift n
  Z : QACorner.Facets (Coeff.pi p t) j J' (SAV.GK k) L.U
  realization : T.cut.Realizes L.inc L.ρ L.h Z

theorem of_fit (T : PieceTable F j ht E Y u v J' side L.P L.shift n)
    (fit : ∀ I ⊂ D, (C₀).Fits u₀ v₀ I) :
    Nonempty (L.Realization F j ht side E Y u v J' n) := by
  suffices hh : Scaled.Fits π L.h LinearMap.id L.inc
      (shifted G u v (actSign p t side) L.P.representation
        (L.P.values side G u v) L.shift) D by
    obtain ⟨Z,rz⟩ := T.cut.to_lattice _ L.ρ L.inj L.stable hh
    exact ⟨⟨T,Z,rz⟩⟩
  intro g I hi
  rw [← L.grid_raw F j ht side Y u v I]
  exact fit I hi g

theorem standard_lift (P : QADuality.Piece A p t) (c₀ : P.lattice)
    (ξ : level P.proj.operator 1 ≃+ R) (T : PieceTable F j ht E Y u v J' side P c₀ n) :
    Nonempty ((standard P c₀ ξ).Realization F j ht side E Y u v J' n) := by
  obtain ⟨Z,rz⟩ := T.cut.original
  exact ⟨⟨T,Z,rz⟩⟩

def AtVertex (ρ : DiscreteAction (SAV.GK k) L.M) :=
  ∀ g n y, ρ.act g (L.q.value n y) = L.q.value n
    (scalar p t (atVertex G u v side D g)⁻¹ • L.ρ g y)

theorem standard_at (P : QADuality.Piece A p t) (c₀ : P.lattice)
    (ξ : level P.proj.operator 1 ≃+ R) :
    (standard P c₀ ξ).AtVertex F j ht side Y u v J'
      (P.action (atVertex G u v side D) (signed_lc _ _ _)) :=
  fun g n x => (P.component_act _ _ g n x).symm

namespace Realization
variable {L F j ht side E Y u v J'} (B : L.Realization F j ht side E Y u v J' n)

theorem raw_eq (I : Finset (Fin l)) (hi : I ⊂ D) (g : SAV.GK k) :
    (C₀).raw u₀ v₀ I g = π^(#I+L.h) • L.inc (B.Z.raw g I) := by
  rw [L.grid_raw F j ht side Y u v I,B.T.cut.coefficient I hi,Pi.smul_apply,
    B.realization.coeff g I (Finset.ssubset_iff_subset_ne.mp hi).1,pow_add π,mul_smul]

include B in
theorem fit (I : Finset (Fin l)) (hi : I ⊂ D) : (C₀).Fits u₀ v₀ I :=
  fun g => ⟨B.Z.raw g I,B.raw_eq I hi g⟩

theorem continuous : B.Z.continuous :=
  B.realization.continuous L.inj L.inside B.T.continuous

variable {ρ : DiscreteAction (SAV.GK k) L.M} (sρ : ρ.stable L.δ)
    (top : L.AtVertex F j ht side Y u v J' ρ)

include top in
theorem compatible : L.q.Compatible B.Z ρ := by
  intro g n y
  rw [B.realization.slope_eq,B.realization.base_eq,upper_weight L.ρ B.T.cut.out]
  exact top g n y

def projection : QACorner.Projection B.Z sρ := L.q.projection sρ (B.compatible top)

theorem coeff_eq (I : Finset (Fin l)) (hi : I ⊂ D) (g : SAV.GK k) :
    (C₀).coeff u₀ v₀ (Arch.group k g) I = L.ξ ((B.projection sρ top).table g I) := by
  rw [Column.coeff,MulEquiv.symm_apply_apply,QACorner.Projection.table,projection,L.q.first]
  exact Column.decode_eq C₀ #I (y := B.Z.raw g I) (B.raw_eq I hi g)

end Realization
end Working
end QAProbe.Native
#print axioms QAProbe.Native.Working.of_fit
#print axioms QAProbe.Native.Working.standard_lift
#print axioms QAProbe.Native.Working.standard_at
#print axioms QAProbe.Native.Working.Realization.raw_eq
#print axioms QAProbe.Native.Working.Realization.fit
#print axioms QAProbe.Native.Working.Realization.continuous
#print axioms QAProbe.Native.Working.Realization.compatible
#print axioms QAProbe.Native.Working.Realization.projection
#print axioms QAProbe.Native.Working.Realization.coeff_eq
