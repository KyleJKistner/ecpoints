import MRChecks.Density
import MRChecks.Tight

/-!
# Combining the residual tail estimate with the array obstruction

The inputs to this reduction concern the actual finite samples. They
are not a formalization of the arithmetic of abelian varieties. The
exceptional mass allowance 1/(b+1) can absorb any o(1) error, since b is
fixed before taking the conductor limit.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Conductor
open Finset Filter MRChecks.Tight MRChecks.Density
open scoped Topology

structure Pool where
  Ω : Type
  [finite : Fintype Ω]
  weight : Ω → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  lengths : Ω → Finset ℕ
  /-- E.g. the sum of the two residual dimensions. This can exceed the
  number of distinct finite lengths by an arbitrarily large amount. -/
  size : Ω → ℕ
  controls : ∀ x, #(lengths x) ≤ size x

attribute [instance] Pool.finite
variable (u : Pool)

def mass := ∑ x, u.weight x

def loss (d : ℕ) := ∑ x, if u.size x ≤ d then 0 else u.weight x

def clip (d : ℕ) : Windows.Slice d where
  Ω := u.Ω
  weight := fun x => if u.size x ≤ d then u.weight x else 0
  pos := by intro x; split; exact u.nonneg x; exact le_rfl
  lengths := fun x => if u.size x ≤ d then u.lengths x else ∅
  bound := by intro x; split; exact (u.controls x).trans (by assumption); simp

theorem split_mass (d : ℕ) :
    mass u = loss u d + Windows.mass (clip u d) := by
  change ∑ x, u.weight x = (∑ x, if u.size x ≤ d then 0 else u.weight x) +
    ∑ x, if u.size x ≤ d then u.weight x else 0
  rw [← sum_add_distrib]
  refine sum_congr rfl ?_
  intro x _
  split <;> simp

variable {X : Type} (f : Filter X) (p : ℕ) [Fact p.Prime]

/-- A finite family covering all the point-rank contributions. A run in
the mixture is needed only for the local experiment with independent
labels. The field comparison, the transfer of large lengths to those
runs and the existence of array limits are arithmetic inputs. -/
structure Input (rank : X → ℝ) where
  T : Type
  [finite : Fintype T]
  pools : T → X → Pool
  factor : ℝ
  nonneg : 0 ≤ factor
  count : ∀ᶠ x in f, rank x ≤ factor * ∑ t, mass (pools t x)
  cutoff : T → ℕ → ℕ
  constants : T → Constants
  residual : ∀ t b, ∀ᶠ x in f, ∃ D : Mixture (constants t) b,
    loss (pools t x) (cutoff t b) ≤ 1/((b:ℝ)+1) + charge (constants t) D
  arrays : ∀ t b, ∃ colors cap l,
    Arrays f p (fun x => clip (pools t x) (cutoff t b)) colors cap l

attribute [instance] Input.finite

variable {rank : X → ℝ} (A : Input f p rank)

theorem discarded (t : A.T) (b : ℕ) :
    ∀ᶠ x in f, loss (A.pools t x) (A.cutoff t b) * ((b:ℝ)+1) ≤ 1+2 * budget (A.constants t) := by
  filter_upwards [A.residual t b] with x hx
  obtain ⟨D,hD⟩ := hx
  apply (mul_le_mul_of_nonneg_right hD (by positivity : 0 ≤ (b:ℝ)+1)).trans
  rw [add_mul, div_mul_cancel₀ _ (by positivity)]
  exact add_le_add le_rfl (uniform_tail _ D)

include A in
theorem reduction (ε : ℝ) (he : 0 < ε) : Nonempty (Reduction f p rank ε) := by
  let D := fun t => 1+2 * budget (A.constants t)
  obtain ⟨b,hb⟩ := exists_nat_gt ((A.factor * ∑ t, D t)/ε)
  have cap : A.factor * (∑ t, D t) < ε * ((b:ℝ)+1) := by
    rw [mul_comm ε]
    exact (div_lt_iff₀ he).mp (hb.trans (lt_add_one _))
  have all := eventually_all.mpr (fun t => discarded f p A t b)
  refine ⟨⟨A.T,fun t => A.cutoff t b,fun t x => clip (A.pools t x) (A.cutoff t b),
    fun t => A.arrays t b,A.factor,?_⟩⟩
  filter_upwards [A.count,all] with x hx cost
  apply hx.trans
  simp_rw [fun t => split_mass (A.pools t x) (A.cutoff t b)]
  rw [sum_add_distrib,mul_add]
  apply add_le_add _ le_rfl
  have h := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun t _ => cost t)) A.nonneg
  rw [← sum_mul,← mul_assoc] at h
  exact le_of_mul_le_mul_right (h.trans cap.le) (by positivity)

/-- Density one from the exposure and record hypotheses plus the
equal-rank discrepancy bound, for any common conductor filter. -/
theorem stability (hp : 2 < p) (equal remainder : X → ℝ)
    (pos : ∀ᶠ x in f, 0 ≤ rank x) (division : Tendsto remainder f (𝓝 0))
    (count : ∀ᶠ x in f, 1 - (rank x + remainder x) ≤ equal x ∧ equal x ≤ 1)
    (data : Input f p rank) : Tendsto equal f (𝓝 1) :=
  Density.one f p hp rank equal remainder pos (reduction f p data) division count

end MRChecks.Conductor
#print axioms MRChecks.Conductor.stability
