import Bridge.PowerTrialUniform

/-!
# Mass of adaptive blocks without conditioning on future regularity
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace ECPoints.Exclusion.Pair.Row
open ECPoints.Curve.Sampling.Moments
open ECPoints.PowerLocal.Conditioning
open Selmer Selmer.Trials Selmer.Exposure
open scoped Classical

variable {A : Type*} [Fintype A]


variable {I J : Type} [Fintype I] [DecidableEq I]
    {X : I → Type} [∀ i, Fintype (X i)]
    (P : Search (∀ i, X i) J) (s r D : ℕ)


/-- Only a pending, nonexceptional past needs to offer a fresh coordinate. -/
def offers : Prop :=
  ∀ i < s, ∀ j < r, ∀ x, P.pending r i j x → ¬(P.trial i j x).exceptional →
    ∃ (S : Finset I) (u : I), u ∉ S ∧ Past S (P.seen i j) ∧
      ∃ A : X u → Prop, 1 / (2 * (D:ℝ)) ≤ prob A ∧
        ∀ y, P.seen i j y = P.seen i j x → A (y u) → (P.trial i j y).hit

theorem lower (supply : offers P s r D) :
    P.Lower (law _) s r (1 / (2 * (D:ℚ))) := by
  intro i hi j hj x hx ok
  obtain ⟨S,u,hu,hpast,A,count,success⟩ := supply i hi j hj x hx ok
  let H := fun y => P.seen i j y = P.seen i j x
  have history : Past S H := by
    intro y z h
    unfold H
    rw [hpast y z h]
  have rate : 1 / (2 * (D:ℚ)) ≤ (law _).mass A := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [real_mass]
    push_cast
    exact count
  refine le_trans ?_ ((law _).mono (A := fun y => H y ∧ A (y u))
    (fun y h => ⟨h.1,success y h.1 h.2⟩))
  rw [fresh hu H history A, mul_comm]
  exact mul_le_mul_of_nonneg_left rate ((law _).mass_nonneg H)

variable [Fintype J]

theorem failed (adapt : P.Adapted s r) (supply : offers P s r D) (pos : 0 < D) :
    prob (fun x => P.enter x ∧ ¬P.found s r x) ≤
      prob (P.interrupted s r) + s * (1 - 1 / (2 * (D:ℝ))) ^ r := by
  have h := P.stopped_failure (law _) adapt (lower P s r D supply) (rate_le_one pos)
  have hc := (Rat.cast_le (K := ℝ)).mpr h
  rw [real_mass,Rat.cast_add,real_mass] at hc
  push_cast at hc
  exact hc

end ECPoints.Exclusion.Pair.Row

#print axioms ECPoints.Exclusion.Pair.Row.lower
#print axioms ECPoints.Exclusion.Pair.Row.failed
