import MRChecks.Conditioning
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Restricting an unnormalized test to a column of prescribed readings

The empirical and ideal masses can vanish at incompatible cells. The
feasibility criterion applies to the sum over the designated column.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Fourier
open Finset
open scoped BigOperators

variable {A G : Type} [AddCommGroup A] [Fintype A] [Fintype G]

abbrev mode (f : A → ℝ) := Conditioning.transform f

def weight (u : G → A → ℝ) (r : A) : ℝ := ∑ g, u g r
def law (u : G → A → ℝ) (r : A) (g : G) : ℝ := u g r / weight u r

def Control (u v : G → A → ℝ) (δ : ℝ) : Prop :=
  ∀ g χ, ‖mode (fun a => u g a - v g a) χ‖ ≤ δ

theorem conditioned (u v : G → A → ℝ) (r : A) (δ : ℝ)
    (h : Control u v δ) (nonneg : ∀ g a, 0 ≤ u g a)
    (small : Fintype.card G * δ < weight v r) :
    0 < weight u r ∧
    (∑ g, |law u r g - law v r g|) ≤ (2 * (Fintype.card G * δ)) / weight v r := by
  rw [← mul_assoc]
  exact Conditioning.fiber u v nonneg h r small

end MRChecks.Fourier
