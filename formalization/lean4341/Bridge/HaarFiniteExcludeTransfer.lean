import Bridge.HaarFiniteMarkedLimit
import Bridge.PowerLocalSplitMixture

/-!
# Transfer of negligible events outside the auxiliary prime set

The cutoffs for the tame tuple are X divided by the exact local cost
of the primes in S₀. Here S₀ is p together with an arbitrary finite set T.
All labels away from S₀ agree with the actual character on inertia.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 8000

namespace ECPoints.Conductor.HaarFinite.Tame
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open Function Filter
open scoped Classical Topology

variable {G : Type} [CommGroup G] [Fintype G] {X : ℝ}
variable {p : Nat.Primes} {n : ℕ} (T : PrimeSet)

theorem read_value (x : Coordinates p n G X) {q : Nat.Primes} (h : q ≠ p) :
    read (realize x).val q = Split.value x.2 q := by
  by_cases hq : q.val ∈ x.2.1.val.primeFactors
  · exact (combine_read x.1 x.2 ⟨q.val,hq⟩).trans
      (Split.value_factor x.2 ⟨q.val,hq⟩).symm
  · rw [Split.value,dite_eq_right hq]
    exact (combine_tame x.1 x.2 h _ (lift_mem _)).trans (assemble_off x.2 hq (lift_mem q))

def adjusted (x : Coordinates p n G X) : ℝ :=
  X / (cost x.1 : ℝ) / Split.cost (Split.record T x.2)

def reduced (x : Coordinates p n G X) : Sample G ({p} ∪ T) (adjusted T x) :=
  Split.keep T x.2

theorem reduced_read (x : Coordinates p n G X) {q : Nat.Primes} (h : q ∉ ({p} ∪ T : PrimeSet)) :
    Split.value (reduced T x) q = read (realize x).val q := by
  have hp : q ≠ p := fun e => h (Finset.mem_union_left _ (Finset.mem_singleton.mpr e))
  have ht : q ∉ T := fun ht => h (Finset.mem_union_right _ ht)
  exact (Split.value_keep T x.2 ht).trans (read_value x hp).symm

theorem reduced_conductor (x : Coordinates p n G X) :
    kwConductor (IntermediateField.fixedField (realize x).val.ker) =
      cost x.1 * Split.modulus (Split.chosen (Split.record T x.2)) *
      (reduced T x).1.val := by
  rw [mul_assoc]
  exact (exact_conductor x.1 x.2).trans
    (congrArg (fun a => cost x.1 * a) (Split.modulus_keep T x.2))

variable (p) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
  (P : ∀ Y, Sample G ({p} ∪ T) Y → Prop)

def outsideEvent (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (P : ∀ Y, Sample G ({p} ∪ T) Y → Prop) (X : ℝ) (f : Characters G X) : Prop :=
  P _ (reduced T ((allEquiv p hp hG X).symm f))

theorem induced_negligible (h : Tendsto (fun Y => prob (P Y)) atTop (𝓝 0)) :
    Tendsto (fun X => prob (outsideEvent p T hp hG P X)) atTop (𝓝 0) := by
  have hk := Split.tendsto_keep {p} T P h
  have ht := Mixture.tendsto_prob_rescaled (T := Sample G {p})
    (fun w : Choices p (level p hG) G => (cost w : ℝ)) cost_real_pos
    (fun _ x => P _ (Split.keep T x)) hk
  apply ht.congr'
  exact Eventually.of_forall fun X =>
    (prob_equiv (allEquiv p hp hG X).symm
      (fun x => P _ (reduced T x))).symm

theorem marked_negligible [Nontrivial G]
    (h : Tendsto (fun Y => prob (P Y)) atTop (𝓝 0)) :
    Tendsto (fun X => prob (fun φ : ↥(MarkedSpace G X) =>
      outsideEvent p T hp hG P X (removeMark p hp hG φ))) atTop (𝓝 0) := by
  have ha := induced_negligible p T hp hG P h
  have hb := transfer_events p hp hG (outsideEvent p T hp hG P)
    (fun X φ => outsideEvent p T hp hG P X (removeMark p hp hG φ)) (fun _ _ => Iff.rfl)
  simpa only [sub_sub_cancel,sub_zero] using ha.sub hb

end ECPoints.Conductor.HaarFinite.Tame

#print axioms ECPoints.Conductor.HaarFinite.Tame.reduced_read
#print axioms ECPoints.Conductor.HaarFinite.Tame.reduced_conductor
#print axioms ECPoints.Conductor.HaarFinite.Tame.marked_negligible
