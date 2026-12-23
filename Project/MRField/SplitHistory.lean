import MRField.LiftChoice
import MRField.LabelLaw

/-!
# A joint law over the previously chosen places
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical


namespace Auxiliary
open Local Place Finset IntermediateField Frobenius
variable {K M L : IntermediateField ℚ ℂ} [NumberField K] [NumberField M] [NumberField L]
  {n : ℕ} [NeZero n] {F : Finset Kˣ} {r : Nat.Primes}

variable {ζ : L} {S : Finset (FinPlace K)} {u : Set Nat.Primes}
open Ray

open Primes Prime.PIT
variable {h : K ≤ L} {v : FinPlace K}

open Primes.Cells Sites Euler Ray Symbols
variable {A : Type} (s : Setup h n) {c : Atom K n → A}
  {U X a b : ℝ} {i j J : ℕ} {I : Type} [Fintype I]
  {t : I → FinPlace K} {α : I → Kˣ}

variable {s} {G : Type} [Group G] [Fintype G] {N : ℕ} [NeZero N]
  {R : Finset Nat.Primes} {C : ℝ} {ρ : GK L →* G}


def kummerPart (s : Setup h n) (α : I → Kˣ) :=
  groupMap s.primitive (inc h) α

abbrev History (s : Setup h n) (α : I → Kˣ) (ρ : GK L →* G) :=
  ImageOf ρ (kummerPart s α)

abbrev HistoryTrial (s : Setup h n) (α : I → Kˣ) (ρ : GK L →* G)
    (N : ℕ) (R : Finset Nat.Primes) (U : ℝ) (i j : ℕ) :=
  Trials L (History s α ρ) N R U i j

def Shield.read (d : Shield s c t R U X i j)
    (α : I → Kˣ) (ρ : GK L →* G) (u : HistoryTrial s α ρ N R U i j) :=
  traceOf (ρ.prod (kummerPart s α)).rangeRestrict d.avoid u

theorem Shield.law (d : Shield s c t R U X i j)
    (hd : n ∣ N) (ha : ∀ j, Pole s.S (t j) (α j))
    (budget : Budget L N U X C i) (hq : IsLocallyConstant ρ)
    (he : ∀ g : G, g ^ N = 1) (hs : Quiet ρ R)
    (hg : (Nat.card (History s α ρ) : ℝ) ≤ C^i) (hr : (R.card : ℝ) ≤ C^i) :
    Law (d.read α ρ : HistoryTrial s α ρ N R U i j → _) (endpt U i j) (width i) (rate N) := by
  let _ := incAlg h
  have := s.gal
  have := galoisRel h
  exact budget.join hq (groupMap_lc _ _ _) he hd Symbols.exponent hg d.avoid hs
    (marked_quiet s.primitive d.safe ha) hr d.cap j

omit [Fintype G] in
theorem Shield.projection (d : Shield s c t R U X i j)
    (hn : 1 < n) (hu : 0 < U) (hd : n ∣ N) (ha : ∀ j, Pole s.S (t j) (α j))
    (u : HistoryTrial s α ρ N R U i j) :
    atSlot n α (d.take hn hu hd u) = (d.read α ρ u).val.2 :=
  d.reading hn hu hd ha (rightProj ρ (kummerPart s α)) (joint_projections ..).2 u

omit [Fintype G] [NeZero N] in
theorem Shield.history (d : Shield s c t R U X i j)
    (u : HistoryTrial s α ρ N R U i j) :
    (d.read α ρ u).val.1 =
      CyclicTests.rotate u.2.2.2
        (Frobenius.read ρ (d.avoid _ (mem_segment.mp u.1.prop).2.2) u.2.1 u.2.2.1.val.1) :=
  rfl

end Auxiliary
end MRField
#print axioms MRField.Auxiliary.Shield.law
#print axioms MRField.Auxiliary.Shield.projection
