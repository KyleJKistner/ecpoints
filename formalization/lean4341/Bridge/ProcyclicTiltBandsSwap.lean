import Bridge.ProcyclicTiltBandsComplete
import Bridge.ProcyclicTiltBandsMask

/-!
# One record-driven bit exchange on the full pair space
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxErrors 2
set_option maxRecDepth 8500

namespace ECPoints.Exclusion.Pair.Sites
open Filter Finset
open scoped Topology Classical


open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning Tame
open ECPoints.PowerLocal.Box
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open ECPoints.Global.NorthBridge
set_option synthInstance.maxHeartbeats 180000

variable {G : Type} [CommGroup G] [Fintype G]
  {T : PrimeSet} {X : ℝ} {p : Nat.Primes} {k n : ℕ}

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
    (ℓ : G →* Multiplicative (ZMod (p.val^(k+1)))) (move : ℕ → Prop)
    (T : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (C : Subgroup G) (N : ℕ) (bits : Fin N → Bool)

/-- Embed the actual marked sample in the exchange construction.
Only cells having one ready draw and a spare interval are active. -/
def bandFrame : SwapFrame ↥(MarkedSpace G X)
    (Snapshot G p k (Tame.level p hG) T) (Option (Nat.Primes × G)) where
  tag := record E p k ℓ move T hp hG
  entry := entryAt p T hp hG
  ready a := BoxReady X (reduced T (markedCoordinates p hp hG a)) ∧
    N+1 ≤ (bands C (record E p k ℓ move T hp hG a)).card
  mask := bandMask C N bits
  separate a h := entry_separate E p k ℓ move T hp hG a h.1
  complete a h := entry_complete E p k ℓ move T hp hG a h.1
    (bandMask C N bits (record E p k ℓ move T hp hG a))

def bandSwap : Equiv.Perm (↥(MarkedSpace G X) × ↥(MarkedSpace G X)) :=
  (bandFrame E p k ℓ move T hp hG C N bits).perm

local notation "P₀" => bandFrame (X := X) E p k ℓ move T hp hG C N bits
local notation "W₀" => bandSwap (X := X) E p k ℓ move T hp hG C N bits
local notation "tag₀" => record (X := X) E p k ℓ move T hp hG

theorem bandSwap_involutive : Function.Involutive (W₀) := (P₀).involutive

variable (z : ↥(MarkedSpace G X) × ↥(MarkedSpace G X))

theorem bandSwap_tags :
    (tag₀) ((W₀) z).1 = (tag₀) z.1 ∧ (tag₀) ((W₀) z).2 = (tag₀) z.2 :=
  (P₀).tags z

theorem bandSwap_redraw [Fintype ↥(MarkedSpace G X)] :
    redraw (tag₀) ((W₀) z) = redraw (tag₀) z := (P₀).preserves z

theorem bandSwap_unchanged
    (h : (tag₀) z.2 ≠ (tag₀) z.1 ∨
      (¬ ∃ a, (tag₀) a = (tag₀) z.1 ∧ BoxReady X (reduced T (markedCoordinates p hp hG a))) ∨
      ¬ N+1 ≤ (bands C ((tag₀) z.1)).card) :
    (W₀) z = z := by
  apply (P₀).identity
  rintro ⟨same,a,ha,ready,room⟩
  change (tag₀) a = (tag₀) z.1 at ha
  rcases h with hn|hn|hn
  · exact hn same
  · exact hn ⟨a,ha,ready⟩
  · rw [← ha] at hn
    exact hn room

end ECPoints.Exclusion.Pair.Sites

#print axioms ECPoints.Exclusion.Pair.Sites.bandSwap_involutive
#print axioms ECPoints.Exclusion.Pair.Sites.bandSwap_tags
#print axioms ECPoints.Exclusion.Pair.Sites.bandSwap_redraw
#print axioms ECPoints.Exclusion.Pair.Sites.bandSwap_unchanged
