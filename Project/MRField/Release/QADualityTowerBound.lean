import MRField.Release.QADualityCompact
import MRField.Release.QADualityRetained

/-!
# A bound uniform across twists on the actual primary image

Every nonzero compatible tower in an invariant subgroup will suffice to
force the first kernel into that subgroup. For a simple summand this
detection property follows below from the arithmetic realization.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 7800
namespace QADuality
open MRField Orbit SAV QAInterp MRChecks.Power MRScout.Lattice
open scoped Classical
variable {k : Type} [Field k] (A : SAV.AbVar k) {p a : ℕ} [hp : Fact p.Prime]
local notation "G" => GK k
local notation "Y" => QAInterp.Trace A p a
local notation "V" => Change.fibre A p a k
local notation "X" => Tors A p a k
local notation "D" => Change.D A p a k
local notation "E" => param A p a k
local notation "R" => Coeff.O p a
local notation "ϖ" => Coeff.pi p a
local notation "ρ" => QAInterp.rep (pointAction A k) p a
local notation "γ" => untwisted (pointAction A k) p a
namespace Piece
open QADuality.Trace
variable {A} (C : Piece A p a) (φ : GK k →* Indices p a) (hc : IsLocallyConstant φ)
local notation "τ" => Change.model A φ hc
local notation "r₀" => ramified p a (pointAction A k) φ hc
local notation "S" => C.proj.e.range
local notation "U" => C.proj.operator
local notation "α" => C.action φ hc

theorem exhausted (y : S) : ∃ m : ℕ, (U^m) y = 0 := by
  obtain ⟨m,hm⟩ := Primary.exhausts
    (ramified p a (pointAction A k) (1 : G →* Indices p a) (IsLocallyConstant.const _)) y.val
  refine ⟨m,Subtype.ext ?_⟩
  exact (C.proj.scale.back_pow m y).trans hm

theorem level_finite [NumberField k] (n : ℕ) : Finite (level U n) := by
  let := C.finite n
  exact Finite.of_equiv _ (C.digitEquiv n).toEquiv

def BoundedIndices (N : ℕ) : Prop :=
  ∀ (ψ : G →* Indices p a) (hψ : IsLocallyConstant ψ) (H : AddSubgroup S),
  (∀ z, z ∈ H → U z ∈ H) → (∀ g z, z ∈ H → (C.action ψ hψ).act g z ∈ H) →
    ¬ level U 1 ≤ H → H ≤ level U N

theorem uniform_indices [NumberField k]
    (test : Lattices.Detects U (fun g z => (α).act g z)) : ∃ N, C.BoundedIndices N := by
  obtain ⟨N,hN⟩ := Lattices.uniform U (fun g z => (α).act g z)
    C.exhausted C.level_finite test
  exact ⟨N,fun ψ hψ H hd hs =>
    hN H ⟨hd,C.twist_invariant ψ hψ H hd φ hc hs⟩⟩

theorem lift_primitive (v : ℕ → S) (h0 : v 0 = 0) (h1 : v 1 ≠ 0)
    (step : ∀ i, U (v (i+1)) = v i) :
    ∃ x : C.lattice, x.val ≠ 0 ∧ ∀ i, C.component i x = v i := by
  let t : Y := ⟨fun i => (v i).val.val,by
    refine ⟨by exact congrArg (fun z : S => z.val.val) h0,fun i => ?_⟩
    rw [pi_smul]
    exact congrArg (fun z : S => z.val.val) (step i)⟩
  have ht : t ∈ C.lattice := (C.range_iff _).mpr fun i => (v i).prop
  refine ⟨⟨t,ht⟩,fun he => h1 ?_,fun i => rfl⟩
  exact Subtype.ext (Subtype.ext (congrArg (fun y : Y => y.val 1) he))

theorem first_le [NumberField k] (H : AddSubgroup S)
    (hd : ∀ z, z ∈ H → U z ∈ H) (h : C.lattice ≤ C.retained H hd) :
    level U 1 ≤ H := by
  intro z hz
  obtain ⟨x,hx⟩ := C.toLevel_surj 1 ⟨z,hz⟩
  have e : C.component 1 x = z := congrArg Subtype.val hx
  exact e ▸ (C.retained_iff H hd x).mp (h x.prop) 1

end Piece
end QADuality
#print axioms QADuality.Piece.exhausted
#print axioms QADuality.Piece.uniform_indices
#print axioms QADuality.Piece.lift_primitive
#print axioms QADuality.Piece.first_le
