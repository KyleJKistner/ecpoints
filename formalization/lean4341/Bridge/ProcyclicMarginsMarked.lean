import Bridge.ProcyclicMarginsJoint
import Bridge.HaarFiniteBothCounts

/-!
# The actual marked sample and the exhaustive alternatives

Apply the archived image dichotomy and the two interval counts to
every active cyclic subgroup. No independent prime events are assumed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Margin
open Filter Finset
open scoped Topology Classical


open Harmonic ECPoints.Conductor ECPoints.Global.NorthBridge ECPoints.Statement
open ECPoints.Conductor.HaarFinite.Tame hiding scale scale_top
open ECPoints.PowerLocal.Conditioning
variable {G H : Type} [CommGroup G] [Fintype G] [Nontrivial G]
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (S : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)

abbrev Mark (G : Type) [CommGroup G] [Fintype G] := Σ X, ↥(MarkedSpace G X)

omit [Nontrivial G] in
def marked_filter (hp : 3 ≤ p.val) (hG : IsPGroup p.val G) : Filter (Mark G) :=
  let _ : ∀ X, Finite ↥(MarkedSpace G X) := fun X => by
    let : Finite (Characters G X) := finite_characters p hp hG X
    exact Finite.of_injective _ (markedEquiv p hp hG X).injective
  typical (fun X => ↥(MarkedSpace G X)) atTop

omit [Nontrivial G] in
theorem marked_event (P : Mark G → Prop) :
    (∀ᶠ y in marked_filter p hp hG, P y) ↔
      Tendsto (fun X => prob (fun z : ↥(MarkedSpace G X) => ¬P ⟨X,z⟩)) atTop (𝓝 0) :=
  Iff.rfl

def allWidths (C : Subgroup G) (d : ℕ) (z : Mark G) :=
  fullNumber E p S C d z.2.val

def retainedWidths (C : Subgroup G) (d : ℕ) (z : Mark G) :=
  chosenNumber E p S C d z.1 z.2.val

def markedScale (z : Mark G) := scale z.1


local notation "μ" => marked_filter p hp hG
local notation "T₀" => markedScale (G := G)
local notation "A₀" => allWidths (G := G) E p S
local notation "B₀" => retainedWidths (G := G) E p S

omit [Nontrivial G] in
theorem marked_top : Tendsto (T₀) (μ) atTop := by
  let _ : ∀ X, Finite ↥(MarkedSpace G X) := fun X => by
    let : Finite (Characters G X) := finite_characters p hp hG X
    exact Finite.of_injective _ (markedEquiv p hp hG X).injective
  exact scale_top.comp (sample_index (Ω := fun X => ↥(MarkedSpace G X)))

theorem marked_freq :
    Frequencies (μ) (T₀) E p (A₀) 1 ∧ Frequencies (μ) (T₀) E p (B₀) (19/20) := by
  let _ : ∀ X, Finite ↥(MarkedSpace G X) := fun X => by
    let : Finite (Characters G X) := finite_characters p hp hG X
    exact Finite.of_injective _ (markedEquiv p hp hG X).injective
  exact both_frequencies (T := scale) (D := (A₀)) (S := (B₀)) (l := atTop)
    (fun {_} hC {_} order d {_} hd => marked_both_counts E p S hp hG hC order d hd)

variable [CommGroup H] [Finite H] [Nontrivial H] [IsCyclic H]
    (π : G →* H) (sur : Function.Surjective π)

include sur in
theorem alternatives (hi : (residual E p).IsIrreducible) :
    (Function.Surjective (residual E p).asGroupHom ∧
      Narrow (μ) (T₀) (volume π (A₀) 1) (volume π (A₀) 2) (volume π (B₀) 1)
        (alpha π p) (secondAlpha π p)) ∨
    ((¬ p.val ∣ Nat.card (residual E p).asGroupHom.range) ∧
      Wide (μ) (T₀) (volume π (A₀) 1) (volume π (A₀) 2) (volume π (B₀) 2)
        (beta π E p)) := by
  obtain ⟨ha,hb⟩ := marked_freq E p S hp hG
  exact Margin.split π sur hG hp hi ha hb

end ECPoints.Curve.Sampling.Moments.Counts.Margin

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Margin.marked_event
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Margin.marked_top
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Margin.marked_freq
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Margin.alternatives
