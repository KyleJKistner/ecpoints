import Bridge.ProcyclicTiltSiteChosen
import Bridge.ProcyclicTiltEndpoint

/-!
# The entire initial rank contribution on a restored silent fibre
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site
open Filter Finset
open scoped Topology Classical


open ECPoints.PowerLocal ECPoints.PowerLocal.Box
open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Conductor.HaarFinite.Tame
open ECPoints.Global.NorthBridge ECPoints.Statement
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
attribute [local instance] isGalois_fixedField


variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (d : ℕ) (π : G →* Sampling.Cyclic p (d+1))
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : PrimeSet)
    (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (hb : ∀ q, IsBadPrime E p q → q ∈ ({p} ∪ S : PrimeSet))
    {X : ℝ} {C : Subgroup G} (φ : ↥(MarkedSpace G X))
    (A : Box.Silent X (reduced S (markedCoordinates p hp hG φ)) (MarkedData.width E p) C)

local notation "f₀" => markFiber p S hp hG φ A
local notation "J₀" => activeSites E p S hp hG d π φ

open Module
local notation "Q₀" => selected p d π E S hp hG φ
local notation "P₀" => plan p d π E S hp hG φ (↑(Q₀)) (Finset.toList (Q₀))
local notation "W₀" => FixedRow.row E (P₀)
local notation "j₀" => select p d π E S hp hG φ (↑(Q₀)) hb
local notation "r₀" => frobValues E p S hp hG d π φ

def fixedCost (_ : Margin.Mark G) : ℝ := ((c₃ E p + S.card * 2 : ℕ) : ℝ)

def initialRank :=
  finrank (ZMod p) (stage E p d (π.comp φ.val.val) (↑(Q₀)))

def probabilities :=
  ((Q₀).toList.map (inertiaType φ.val)).map (probability p d π)

include hb in
theorem first_cost (sur : Function.Surjective π) (ψ : ↥(Set.range (f₀)))
    (ok : ¬ rejected p d π E S (fixedCost p E S) ψ.val) :
    (W₀).load ≤ (W₀).credit ∧
    base ^ initialRank p d π E S hp hG ψ.val ≤
      (W₀).cost ((j₀).read ((r₀) ψ.val)) ∧
    (W₀).t = probabilities p d π E S hp hG ψ.val := by
  obtain ⟨ψ,y,rfl⟩ := ψ
  change ¬ rejected p d π E S (fixedCost p E S) ((f₀) y) at ok
  have hs := selected_slots p d π E S hp hG hb ((f₀) y)
  have hd := no_debit p d π E S hp hG hb ((f₀) y)
  have eq := same_selected p d π E S hp hG hb φ A y
  rw [← eq] at hs hd
  have obs := observed p d π E S hp hG hb φ A (↑(Q₀)) (Q₀).toList y hs
  have loss : debitCount p d π E S ⟨X,(f₀) y⟩ (Q₀).toList ≤
      fixedCost p E S ⟨X,(f₀) y⟩ := hd.trans_le (Nat.cast_nonneg _)
  have h := FixedRow.bounds E S (↑(Q₀)) hp hG (P₀) ⟨X,(f₀) y⟩ (fixedCost p E S)
    (Q₀).toList _ sur (not_not.mp ok) obs loss le_rfl le_rfl
  refine ⟨h.1,?_,?_⟩
  · change base ^ initialRank p d π E S hp hG ((f₀) y) ≤ _
    unfold initialRank
    rw [← eq]
    exact h.2
  change (P₀).t.map (probability p d π) = probabilities p d π E S hp hG ((f₀) y)
  rw [obs.order,probabilities,← eq]

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site.initialRank
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site.probabilities
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site.first_cost
