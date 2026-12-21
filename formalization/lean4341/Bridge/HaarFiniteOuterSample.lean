import Bridge.HaarFiniteInertiaCount

/-!
# Transfer for statistics evaluated at the original conductor bound

After removing the fixed places, the remaining cutoff is Y = X / c.
The prime predicate is still evaluated at X. The finite mixture argument
allows a separate estimate for each fixed multiplier c ≥ 1.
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

attribute [local instance] isGalois_fixedField
variable {G : Type} [CommGroup G] [Fintype G] (p : Nat.Primes)
  (T : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
  (P : ℝ → ∀ Y, Sample G ({p} ∪ T) Y → Prop)

def outerEvent (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (P : ℝ → ∀ Y, Sample G ({p} ∪ T) Y → Prop) (X : ℝ) (f : Characters G X) : Prop :=
  outsideEvent p T hp hG (P X) X f

theorem outer_negligible
    (h : ∀ c : ℝ, 1 ≤ c →
      Tendsto (fun Y => prob (P (c * Y) Y)) atTop (𝓝 0)) :
    Tendsto (fun X => prob (outerEvent p T hp hG P X)) atTop (𝓝 0) := by
  let W := Choices p (level p hG) G
  let B := Split.BadChoices G {p} T
  have small (w : W) (b : B) : Tendsto (fun X : ℝ =>
      prob (P X (X / (cost w : ℝ) / Split.cost b))) atTop (𝓝 0) := by
    have hw : (1 : ℝ) ≤ cost w := by exact_mod_cast cost_pos w
    have hb : 1 ≤ Split.cost b := by
      rw [Split.cost]
      exact_mod_cast Split.modulus_pos _
    let c := (cost w : ℝ) * Split.cost b
    have hc : 1 ≤ c := one_le_mul_of_one_le_of_one_le hw hb
    have hp' : 0 < c := zero_lt_one.trans_le hc
    have hlim := (h c hc).comp (tendsto_id.atTop_div_const hp')
    refine hlim.congr' (Eventually.of_forall fun X => ?_)
    change prob (P (c * (X / c)) (X / c)) = prob (P X (X / (cost w : ℝ) / Split.cost b))
    rw [mul_div_cancel₀ X hp'.ne',div_div]
  have tame (w : W) : Tendsto (fun X : ℝ =>
      prob (fun x : Sample G {p} (X / (cost w : ℝ)) =>
        P X _ (Split.keep T x))) atTop (𝓝 0) := by
    exact Mixture.tendsto_prob_equiv
      (A := fun X : ℝ => fun b : B => Sample G ({p} ∪ T) (X / (cost w : ℝ) / Split.cost b))
      (fun X b => P X _) (small w) (fun X => Split.equiv G {p} T (X / (cost w : ℝ)))
      _ (fun _ _ => Iff.rfl)
  exact Mixture.tendsto_prob_equiv
    (A := fun X : ℝ => fun w : W => Sample G {p} (X / (cost w : ℝ)))
    (fun X _ x => P X _ (Split.keep T x)) tame (fun X => (allEquiv p hp hG X).symm)
    _ (fun _ _ => Iff.rfl)

theorem marked_outer_negligible [Nontrivial G]
    (h : ∀ c : ℝ, 1 ≤ c →
      Tendsto (fun Y => prob (P (c * Y) Y)) atTop (𝓝 0)) :
    Tendsto (fun X => prob (fun φ : ↥(MarkedSpace G X) =>
      outerEvent p T hp hG P X (removeMark p hp hG φ))) atTop (𝓝 0) := by
  have ha := outer_negligible p T hp hG P h
  have hb := transfer_events p hp hG (outerEvent p T hp hG P)
    (fun X φ => outerEvent p T hp hG P X (removeMark p hp hG φ)) (fun _ _ => Iff.rfl)
  simpa only [sub_sub_cancel,sub_zero] using ha.sub hb

include hp hG in
theorem marked_test_frequency [Nontrivial G] {C : Subgroup G}
    (test : Nat.Primes → Prop) (R : ℝ → Nat.Primes → Prop) (hC : C ∈ cyclicSubgroups G)
    {γ : ℝ} (hf : ∀ c : ℝ, 1 ≤ c → frequencyLimit (Extreme.allCount ({p} ∪ T)
      (fun Y => R (c * Y)) (fun _ => inertiaLabels ({p} ∪ T) C test)) γ) :
    ∀ δ : ℝ, 0 < δ → Tendsto (fun X => prob (fun φ : ↥(MarkedSpace G X) =>
      δ ≤ |inertiaCount ({p} ∪ T) C (fun q => R X q ∧ test q) φ.val / scale X - γ|))
      atTop (𝓝 0) := by
  apply Scale.replace p T hp hG
    (fun X φ => inertiaCount ({p} ∪ T) C (fun q => R X q ∧ test q) φ.val)
  intro δ hd
  simp_rw [inertiaCount_eq p T hp hG hC _ test]
  exact marked_outer_negligible p T hp hG (fun X Y x =>
    δ ≤ |Extreme.allCount ({p} ∪ T) (fun _ => R X)
      (fun _ => inertiaLabels ({p} ∪ T) C test) Y x / scale Y - γ|)
    (fun c hc => hf c hc δ hd)

end ECPoints.Conductor.HaarFinite.Tame

#print axioms ECPoints.Conductor.HaarFinite.Tame.outer_negligible
#print axioms ECPoints.Conductor.HaarFinite.Tame.marked_outer_negligible
#print axioms ECPoints.Conductor.HaarFinite.Tame.marked_test_frequency
