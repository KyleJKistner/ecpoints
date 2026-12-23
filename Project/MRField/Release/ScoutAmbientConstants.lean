import MRField.Release.ScoutAmbientStrikes
import MRField.QuotaRoom

/-!
# Choosing the sampling constants once for all candidates

The error tolerance uses the slope and initial offset. It is
independent of the rank threshold, so the number of columns can
be chosen before enlarging that threshold.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6800
namespace MRScout.Residual.Blocks
open OAI.NumberTheory.Transcendence Arith Arith.Local
open MRField MRField.Ambient MRField.Isogeny MRField.Orbit MRField.Change
open Module Function Filter Topology
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {A : SAV.AbVar F}
    {p a l : ℕ} [hp : Fact p.Prime] (N : Candidates A p a l)
    (H : Block N)
local notation "k" => ZMod p
local notation "B" => Arch.number F
local notation "back" => MulEquiv.symm (Arch.group F)


attribute [local instance] vector
open MRChecks.Quotas MRField.Sampling
variable {D : Type} [Fintype D]

def tally (H : Block N) :=
  budgetSize N + baseSize N H + Nat.card N.parameter.ker + Nat.card (Block N) +
    Nat.log p (Nat.card H.H) + finrank k H.H + Nat.card H.H

theorem bounded_family {U : Type} {Y : U → Type} [Finite U] [∀ i, Finite (Y i)]
    (f : ∀ i, Y i → ℕ) : ∃ b : ℕ, ∀ i j, f i j ≤ b := by
  let _ := Fintype.ofFinite (Sigma Y)
  let g : Sigma Y → ℕ := fun t => f t.1 t.2
  have h (t : Sigma Y) : g t ≤ Finset.univ.sup g :=
    Finset.le_sup (f := g) (Finset.mem_univ t)
  exact ⟨_, fun i j => h ⟨i, j⟩⟩

variable (A p a l) in
theorem common_maximum :
    ∃ b : ℕ, ∀ N : Candidates A p a l, ∀ H : Block N, tally N H ≤ b := by
  exact bounded_family (fun N : Candidates A p a l => fun H : Block N => tally N H)

variable (A p a l D) in
theorem constants {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (c : ℕ) :
    ∃ (J d : ℕ) (δ : ℝ) (P : Bounds), 0 < J ∧ 2*u ≤ v*J ∧ 0 < δ ∧
      ∀ N : Candidates A p a l,
        Room u v J (budgetSize N) P ∧ Choices.Large (N := N) P ∧ Size (D := D) N d δ P c := by
  obtain ⟨b,bound⟩ := common_maximum A p a l
  obtain ⟨r,hr,supply,J,hJ,long,short⟩ := Room.choose hu hv b
  let P₀ : Bounds := ⟨b+c+1,0,r,by positivity,le_rfl,hr,b+1,b⟩
  let δ := tolerance P₀ / 2
  have hd : 0 < δ := half_pos (tol_pos P₀)
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨d,hdp⟩ := pow_unbounded_of_one_lt ((b : ℝ)/δ) hp'
  have small : (b : ℝ) / (p:ℝ)^d ≤ δ :=
    (div_le_iff₀ (by positivity : 0 < (p:ℝ)^d)).mpr ((div_lt_iff₀' hd).mp hdp).le
  let P : Bounds := { P₀ with
    M := max (d + (Fintype.card D : ℝ)*b) (((b : ℝ)+1)*d)
    mpos := le_trans (by positivity) (le_max_left _ _) }
  refine ⟨J,d,δ,P,hJ,long,hd,fun N => ?_⟩
  have common := bound N (full N)
  unfold tally at common
  have budget : budgetSize N ≤ b := by omega
  refine ⟨⟨supply,?_⟩,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
  · exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr budget) (by norm_num)) hu.le).trans short
  · change (budgetSize N : ℝ) + 1 ≤ b + (c : ℝ) + 1
    linarith [show (budgetSize N : ℝ) ≤ b by exact_mod_cast budget, Nat.cast_nonneg (α := ℝ) c]
  · intro H
    have h := bound N H
    unfold tally at h
    have start : baseSize N H ≤ b := by omega
    change (baseSize N H : ℝ) ≤ b + (c : ℝ) + 1
    linarith [show (baseSize N H : ℝ) ≤ b by exact_mod_cast start, Nat.cast_nonneg (α := ℝ) c]
  · change Nat.card N.parameter.ker < b+1
    omega
  · change Nat.card (Block N) ≤ b
    omega
  · change (c : ℝ) ≤ b + (c : ℝ) + 1
    linarith [Nat.cast_nonneg (α := ℝ) b]
  · intro H
    have h := bound N H
    unfold tally at h
    have t : Nat.log p (Nat.card H.H) ≤ b := by omega
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr t)
      (Nat.cast_nonneg _))).trans (le_max_left _ _)
  · intro H
    have h := bound N H
    unfold tally at h
    have t : finrank k H.H ≤ b := by omega
    rw [Nat.cast_add,Nat.cast_one]
    exact (mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr t) le_rfl)
      (Nat.cast_nonneg _)).trans (le_max_right _ _)
  intro H
  have h := bound N H
  unfold tally at h
  have t : Nat.card H.H ≤ b := by omega
  have cmp := div_le_div_of_nonneg_right (Nat.cast_le.mpr t) (by positivity : 0 ≤ (p : ℝ)^d)
  refine (add_le_add (cmp.trans small) le_rfl).trans ?_
  exact (add_halves (tolerance P₀)).le

end MRScout.Residual.Blocks
#print axioms MRScout.Residual.Blocks.tally
#print axioms MRScout.Residual.Blocks.bounded_family
#print axioms MRScout.Residual.Blocks.common_maximum
#print axioms MRScout.Residual.Blocks.constants
