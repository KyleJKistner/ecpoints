import Bridge.ProcyclicTiltAllRows
import Bridge.ProcyclicMarginsMarked

/-!
# One marked high-probability certificate for either exposure

The loss allowance can depend on every component of the original mark.
A fixed base height and an arbitrary o(T) number of deletions are allowed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt
open Filter Finset
open scoped Topology Classical


open ECPoints.Conductor ECPoints.Statement ECPoints.PowerLocal.Conditioning
open Margin
variable {G H : Type} [CommGroup G] [Fintype G] [Nontrivial G]
    [CommGroup H] [Finite H] [IsCyclic H] [Nontrivial H]
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (S : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (π : G →* H) (sur : Function.Surjective π)

local notation "μ" => marked_filter p hp hG
local notation "T₀" => markedScale (G := G)
local notation "U" => Margin.volume π (allWidths E p S) 1
local notation "V" => Margin.volume π (allWidths E p S) 2
local notation "L₁" => Margin.volume π (retainedWidths E p S) 1
local notation "L₂" => Margin.volume π (retainedWidths E p S) 2
local notation "a₁" => Margin.alpha π p
local notation "a₂" => Margin.beta π E p

variable (F : Mark G → ℝ)

def narrowEvent (z : Mark G) := Paid (a₁) (markedScale z) ((U) z) ((V) z) ((L₁) z) (F z)
def wideEvent (z : Mark G) := WidePaid (a₂) (markedScale z) ((U) z) ((V) z) ((L₂) z) (F z)

include sur in
theorem certified (hi : (residual E p).IsIrreducible) (loss : Slope (μ) (T₀) F 0) :
    (Function.Surjective (residual E p).asGroupHom ∧
      ∀ᶠ z in (μ), 0 < markedScale z ∧ narrowEvent E p S π F z) ∨
    ((¬ p.val ∣ Nat.card (residual E p).asGroupHom.range) ∧
      ∀ᶠ z in (μ), 0 < markedScale z ∧ wideEvent E p S π F z) := by
  have large := marked_top p hp hG
  have pos := large.eventually_gt_atTop 0
  rcases alternatives E p S hp hG π sur hi with ⟨hf,h⟩ | ⟨hd,h⟩
  · exact Or.inl ⟨hf,pos.and (paid h large loss (by linarith only [h.pos]))⟩
  · exact Or.inr ⟨hd,pos.and (wide_paid h large loss (by linarith only [h.pos]))⟩


def fails (test : Mark G → Prop) (X : ℝ) :=
  prob (fun φ : ↥(MarkedSpace G X) => ¬ test ⟨X,φ⟩)

include sur hp hG in
theorem fixed_allowance (hi : (residual E p).IsIrreducible) (c : ℝ) :
    (Function.Surjective (residual E p).asGroupHom ∧
      Tendsto (fails (narrowEvent E p S π (fun _ => c))) atTop (𝓝 0)) ∨
    ((¬ p.val ∣ Nat.card (residual E p).asGroupHom.range) ∧
      Tendsto (fails (wideEvent E p S π (fun _ => c))) atTop (𝓝 0)) := by
  have h := certified E p S hp hG π sur _ hi (Slope.fixed (marked_top p hp hG) c)
  rcases h with ⟨hf,h⟩ | ⟨hd,h⟩
  · exact Or.inl ⟨hf,(marked_event p hp hG _).mp (h.mono fun _ h => h.2)⟩
  · exact Or.inr ⟨hd,(marked_event p hp hG _).mp (h.mono fun _ h => h.2)⟩

end ECPoints.Curve.Sampling.Moments.Counts.Tilt

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.certified
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.fixed_allowance
