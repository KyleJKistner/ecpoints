import MRField.Release.ScoutAmbientRecord
import MRField.Release.ScoutAmbientSilent
import MRField.Release.ScoutAmbientStrikes

/-!
# A quotient-only interface to the distribution theorem

The analytic input can be stated for arbitrary bounded finite
quotients over the fixed base, with controlled ramification. It
does not need to mention Selmer spaces, pairings or dual witnesses.
-/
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
variable {D : Type} [Group D] (φ : SAV.GK F →* D)
    (base : TrivialOn N φ)
    (cyc : ∀ g ∈ φ.ker, ECPoints.Global.tateLine (Arch.number F) p ((Arch.group F) g) = 1)
    (odd : 2 < p) (d : ℕ) (δ : ℝ)

structure Draw {G Z : Type} [Fintype Z] {D L : Type}
    [Group G] [Group D] [Group L] (π : G →* L) (f : L →* D)
    (δ : ℝ) (good : Z → G → Prop) where
  Ω : Type
  [finite : Fintype Ω]
  [inhabited : Nonempty Ω]
  choice : Ω → Z
  frob : Ω → G
  respects_site : ∀ t, good (choice t) (frob t)
  U : Set D
  [target : Fintype {g : L // f g ∈ U}]
  read : Ω → {g : L // f g ∈ U}
  exact_read : ∀ t, (read t).val = π (frob t)
  mass : ℝ
  balanced : Sites.EqualMass choice mass
  close : Packet.Close read δ

def prime_law : Prop :=
  ∀ H : Block N, ∀ u : Finset I, ∀ j : I, j ∉ u → R.live j → ∀ x : ∀ i, X i,
    ∀ (L : Type) [Group L] [Finite L] (π : SAV.GK F →* L) (f : L →* D),
    Surjective π → (∀ g, f (π g) = φ g) → IsLocallyConstant π →
    Nat.card L ≤ Nat.card D * Nat.card H.H ^ (Nat.card H.H * d) →
    (∀ v : Marked, Good A p v.1 →
      (∀ t ∈ R.sites u x, MRField.Ambient.site F v ≠ MRField.Ambient.site F t) →
      ∀ g ∈ quietAt F v, g ∈ φ.ker → π g = 1) →
    Nonempty (Draw π f δ (realizes N R j x))

omit [Fintype I] [∀ i, Nonempty (X i)] in
theorem distribution [Finite D] (lc : IsLocallyConstant φ) (law : prime_law N R φ d δ) :
    distributed N R φ base cyc odd d δ := by
  intro H u j hj live x W w S Y q _
  obtain ⟨fin,le⟩ := bounded_record N H φ base cyc odd _ _ w q
  let f := MRField.Detection.base S Y (Packet.first q) q.dual
  let _ : Finite (recordGroup S Y (Packet.first q) q.dual) := fin
  obtain ⟨draw⟩ := law H u j hj live x _ (Packet.down q) f
    (QuotientGroup.mk'_surjective _) (fun _ => rfl)
    (continuous_record N H φ base cyc odd _ _ w lc q) le
    (quiet_record N H φ base cyc odd _ _ w q)
  exact ⟨{
    Ω := draw.Ω
    finite := draw.finite
    inhabited := draw.inhabited
    choice := draw.choice
    frob := draw.frob
    respects_site := draw.respects_site
    U := draw.U
    target := draw.target
    read := draw.read
    exact_read := draw.exact_read
    mass := draw.mass
    balanced := draw.balanced
    close := draw.close }⟩

include base cyc in
theorem of_prime_law [Fintype D] (lc : IsLocallyConstant φ)
    (P : Bounds) {c : ℕ} (hc : ∀ H : Block N, covered N H φ odd c)
    (size : Size (D := D) N d δ P c)
    (law : prime_law N R φ d δ) : R.board.Strikes P :=
  strikes N R φ base cyc odd d δ P hc size
    (distribution N R φ base cyc odd d δ lc law)

end MRScout.Residual.Blocks
#print axioms MRScout.Residual.Blocks.Draw
#print axioms MRScout.Residual.Blocks.prime_law
#print axioms MRScout.Residual.Blocks.distribution
#print axioms MRScout.Residual.Blocks.of_prime_law
