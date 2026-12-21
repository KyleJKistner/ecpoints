import Bridge.HaarFiniteInertiaRead
import Bridge.HaarFiniteDivProbability
import Bridge.ConductorCuts

/-!
# Conductor cutoffs on the actual marked sample

The scalar law is exactly the pushforward of the labeled tuple law.
After deleting the finite set, we evaluate the cut at the remaining
cutoff, including both wild and exceptional tame conductors.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

namespace ECPoints.Conductor.HaarFinite.Tame
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open Function Filter
open scoped Classical Topology

variable (G : Type) [CommGroup G] [Fintype G] (S : PrimeSet)

theorem prob_conductor (X : ℝ) (P : ℕ → Prop) :
    prob (fun x : Sample G S X => P x.1.val) = eventProb G S X P := by
  rw [prob,conductor_count G S P X,Nat.card_eq_fintype_card,sample_card]
  rfl

theorem sample_cut (P : ℝ → ℕ → Prop)
    (h : Tendsto (fun X => eventProb G S X (P X)) atTop (𝓝 0)) :
    Tendsto (fun X => prob (fun x : Sample G S X => P X x.1.val)) atTop (𝓝 0) := by
  simpa only [prob_conductor] using h

variable {G} [Nontrivial G] (p : Nat.Primes) (T : PrimeSet)
  (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)

def markedCut (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (P : ℝ → ℕ → Prop) (X : ℝ) (φ : ↥(MarkedSpace G X)) : Prop :=
  let x := markedCoordinates p hp hG φ
  P (adjusted T x) (reduced T x).1.val

theorem marked_cut (P : ℝ → ℕ → Prop)
    (h : Tendsto (fun X => eventProb G ({p} ∪ T) X (P X)) atTop (𝓝 0)) :
    Tendsto (fun X => prob (markedCut p T hp hG P X)) atTop (𝓝 0) :=
  marked_negligible p T hp hG (fun X x => P X x.1.val) (sample_cut G _ P h)

theorem marked_omega_cut :
    Tendsto (fun X => prob (markedCut p T hp hG
      (fun Y m => (Real.log (Real.log Y)) ^ 2 < (m.primeFactors.card : ℝ)) X))
      atTop (𝓝 0) :=
  marked_cut p T hp hG _ (eventProb_omega_gt_T_sq_tendsto_zero G _)

theorem marked_endpoint_cut {c : ℝ} (hc : 0 ≤ c) :
    let α : ℝ → ℝ := fun Y => (1 + (Real.log Y)⁻¹ ^ 2) ^ (c * (Real.log (Real.log Y)) ^ 2)
    Tendsto (fun X => prob (markedCut p T hp hG
      (fun Y m => Y / α Y < (m : ℝ)) X)) atTop (𝓝 0) :=
  marked_cut p T hp hG _ (eventProb_endpoint_shift_tendsto_zero G _ hc)

end ECPoints.Conductor.HaarFinite.Tame

#print axioms ECPoints.Conductor.HaarFinite.Tame.prob_conductor
#print axioms ECPoints.Conductor.HaarFinite.Tame.marked_cut
#print axioms ECPoints.Conductor.HaarFinite.Tame.marked_omega_cut
#print axioms ECPoints.Conductor.HaarFinite.Tame.marked_endpoint_cut
