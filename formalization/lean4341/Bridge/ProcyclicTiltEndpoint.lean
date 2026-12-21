import Bridge.ProcyclicTiltFixed
import Bridge.ProcyclicTiltRetained

/-!
# The width-one comparison on the entire marked space

The hypothesis on each original exposure cell and the resampling
weights are explicit. Neither uses an effective-count cutoff.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt
open Filter Finset
open scoped Topology Classical


open ECPoints.PowerLocal
variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (d : ℕ)
    (π : G →* Sampling.Cyclic p (d+1))

local notation "M" => Sampling.Cyclic p (d+1)

open ECPoints.Conductor ECPoints.Statement ECPoints.Global.NorthBridge
open ECPoints.Conductor.HaarFinite.Tame
open OAI.NumberTheory.RankCircuits.XL North Module
attribute [local instance] isGalois_fixedField

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : PrimeSet) (T : Set Nat.Primes)
   (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)

open ECPoints.Drift ECPoints.Resample
variable {X : ℝ}

/-- The unmasked residual rank on a marked extension. -/
def markedRank (y : ↥(MarkedSpace G X)) :=
  finrank (ZMod p) (stage E p d (π.comp y.val.val) ∅)

/-- Failure of the scalar certificate on the original mark. -/
def rejected (F : Margin.Mark G → ℝ) (y : ↥(MarkedSpace G X)) :=
  ¬ (0 < Margin.markedScale ⟨X,y⟩ ∧ narrowEvent E p S π F ⟨X,y⟩)

variable (F : Margin.Mark G → ℝ)
    [Fintype ↥(MarkedSpace G X)] {C D : Type} [Fintype D]
    {L : D → Type} [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)]
    (record : ↥(MarkedSpace G X) → C)
    (r : ∀ i, Fibre (L i)) (b : D → ℚ) {e : Before r → ↥(MarkedSpace G X)}
    (R good : ↥(MarkedSpace G X) → Prop) (P : ∀ i, FixedRow p d π (L i))

local notation "rank₀" => markedRank p d π E (X := X)
local notation "bad₀" => rejected p d π E S F (X := X)

def Histories : Prop :=
  ∀ x : Before r, ¬ R (e x) → ¬ (bad₀) (e x) → ∃ U l,
    (P x.1).Observed E S hp ⟨X,e x⟩ U l ((r x.1).read x.2) ∧
    debitCount p d π E S ⟨X,e x⟩ l ≤ F ⟨X,e x⟩ ∧
    c₃ E p + S.card * 2 ≤ (P x.1).c ∧ ((P x.1).c : ℝ) ≤ F ⟨X,e x⟩ ∧
    Exposure (rank₀) good (((P x.1).t.map (probability p d π)).map lower)
      (finrank (ZMod p) (stage E p d (π.comp (e x).val.val) U))
      (cell record (e x))


include hG in
theorem marked_tail (sur : Function.Surjective π)
    (pos : ∀ i, 0 ≤ b i)
    (fits : Fits (old r) e (fun _ => 1 / Fintype.card ↥(MarkedSpace G X)))
    (history : Histories p d π E S hp F record r (e := e) R good P)
    (n : ℕ) :
    rate univ (fun y => n ≤ (rank₀) y) ≤
      (∑ i, b i) * (8 / base^n) + (rate univ R + rate univ (bad₀)) +
      (1 - ∑ x, old r x) + ECPoints.Resample.bill r b +
      rate univ (fun y => ¬ good y) := by
  let Z := fun y => R y ∨ (bad₀) y
  have le := rate_cover univ Z R (bad₀) (fun _ h => h)
  refine (retained_tail record r b Z (rank₀) good (fun i => (P i).row E)
    pos ?_ fits n).trans (by linarith only [le])
  intro x hx
  obtain ⟨h₁,h₂⟩ := not_or.mp hx
  obtain ⟨U,l,obs,loss,fixed,charge,exposure⟩ := history x h₁ h₂
  have h := FixedRow.bounds E S U hp hG (P x.1) ⟨X,e x⟩ F l ((r x.1).read x.2)
    sur (not_not.mp h₂) obs loss fixed charge
  exact ⟨h.1,_,exposure,h.2⟩

end ECPoints.Curve.Sampling.Moments.Counts.Tilt

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Histories
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.marked_tail
