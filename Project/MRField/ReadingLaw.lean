import MRField.Release.ScoutAmbientQuotient
import MRField.Release.ScoutAmbientBase
import MRField.FixedFibre
import MRField.FrobAtSlot

/-! # Specializing a uniform bound over old sites to the selected row quotient -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6800
namespace MRScout.Residual.Blocks
open OAI.NumberTheory.Transcendence Arith Arith.Local
open MRField MRField.Ambient MRField.Isogeny MRField.Orbit MRField.Change
open Module Function Filter Topology
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {A : SAV.AbVar F}
    {p a l : ℕ} [hp : Fact p.Prime] (N : Candidates A p a l)
    (H : Block N)
local notation "k" => ZMod p
local notation "B" => Arch.number F
local notation "back" => MulEquiv.symm (Arch.group F)


attribute [local instance] vector
open MRChecks MRChecks.ScalarRows MRChecks.EvaluationLists MRField.Detection
open MRChecks.Quotas Finset
variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (R : Choices N X)
open Auxiliary Sampling
variable (b : FixedBase A p a l)
  (odd : 2 < p) (u : Finset I) (j : I) (x : ∀ i, X i)

variable {Z : Type} [Fintype Z] (place : Z → FinPlace (Arch.number F)) (d : ℕ) (ε : ℝ)
local notation "π₀" => MulEquiv.toMonoidHom back

def sample_base : Prop :=
  ∀ (Γ : Type) [Group Γ] [Fintype Γ] (π : SAV.GK F →* Γ) (f : Γ →* b.group),
    Surjective π → (∀ g, f (π g) = b.π g) → IsLocallyConstant π →
    Nat.card Γ ≤ Nat.card b.group * Nat.card H.H ^ (Nat.card H.H * d) →
    (∀ v : Marked, Good A p v.1 →
      (∀ t ∈ R.sites u x, MRField.Ambient.site F v ≠ MRField.Ambient.site F t) →
      ∀ g ∈ quietAt F v, g ∈ b.π.ker → π g = 1) →
    Nonempty (Sites.SampleLaw (π.comp π₀) f ε (fun z => primeElement (place z)))

local notation "S" => MRField.Ambient.primal N H (R.θ x) (R.sites u x) (b.trivial N)
local notation "Y" => target N H b.π (b.trivial N) b.cycl odd (R.θ x) (R.sites u x)

theorem sample_rows (law : sample_base N H R b u x place d ε)
    {W : Pool N H} (w : usable N H (testKernel b.π) odd (R.θ x) (R.sites u x) W)
    (q : Lists (I := MRField.Detection.indices S) S (Y w) d) :
    Nonempty (Samples.Sample q ε (fun z g => primeElement (place z) (Arch.group F g))) := by
  obtain ⟨fin,le⟩ := bounded_record N H b.π (b.trivial N) b.cycl odd _ _ w q
  let f := MRField.Detection.base S (Y w) (Packet.first q) q.dual
  let _ : Fintype (recordGroup S (Y w) (Packet.first q) q.dual) := Fintype.ofFinite _
  obtain ⟨draw⟩ := law _ (Packet.down q) f (QuotientGroup.mk'_surjective _) (fun _ => rfl)
    (continuous_record N H b.π (b.trivial N) b.cycl odd _ _ w b.lc q) le
    (quiet_record N H b.π (b.trivial N) b.cycl odd _ _ w q)
  exact ⟨{
    Ω := draw.Ω
    finite := draw.finite
    inhabited := draw.inhabited
    choice := draw.choice
    frob := fun t => back (draw.element t)
    respects_site := fun t => by
      rw [MulEquiv.apply_symm_apply]
      exact draw.represents t
    U := draw.U
    target := draw.targets
    read := draw.record
    exact_read := draw.agrees
    mass := draw.weight
    balanced := draw.balanced
    close := draw.close }⟩

end MRScout.Residual.Blocks
#print axioms MRScout.Residual.Blocks.sample_rows
