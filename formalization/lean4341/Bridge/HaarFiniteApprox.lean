import Bridge.HaarFiniteJetTargets

/-!
# Keeping a finite realization through the adic limit

The dual-number theorem is over a finite coefficient ring. It suffices
that one finite matrix in the approximating family has the same residues
as the integral matrix, coefficient by coefficient. Such indices can
be found beyond any specified depth.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 8000

namespace ECPoints.Conductor.HaarFinite

open ECPoints.Statement ECPoints.Global
open Selmer.SwitchRing
open scoped Classical

variable {p : Nat.Primes} {k d l m : ℕ} {I : Type}
local notation "K" => Coef.standard p.val k
local notation "N" => p.val ^ (k + 1)
local notation "Γ" => Selmer.SwitchRing.Switches I (N)

abbrev FiniteSwitchMatrix (p : Nat.Primes) (k d m : ℕ) (I : Type) :=
  Matrix (Fin d) (Fin d) (Frame.B (Coef.standard p.val k).C m I)

variable [Fintype I] [DecidableEq I]
    {A : ∀ n : ℕ, FiniteSwitchMatrix p k d (n + 1) I}
    {Δ : SwitchMatrix p k d I}

theorem sameResidues_of_approximates (h : Adic.Approximates (K).C A Δ) (b : ℕ) :
    ∃ n ≥ b, SameResidues Δ ((K).C.residue (Nat.succ_pos n)) (A n) := by
  obtain ⟨n, Z, hn, hlow, hhigh⟩ := h (b + 1)
  refine ⟨n, Nat.le_of_succ_le_succ hn, ?_⟩
  intro i j g
  have he := (Adic.reduce_iff (K).C Z Δ (b + 1)).mp hlow i j g
  have hz : (K).C.ρ (coeff (Z i j) g) = (K).C.ρ (coeff (Δ i j) g) := by
    simpa only [(K).C.residue_apply] using
      congrArg ((K).C.residue (Nat.succ_pos b)) he
  rw [← hhigh, ← hz]
  exact ((K).C.residue_apply (Nat.succ_pos n) (coeff (Z i j) g)).symm

/-- The same n works for all targets, arrays and bit specializations. -/
theorem read_of_approximates (h : Adic.Approximates (K).C A Δ)
    (hmin : Δ.map (Selmer.SwitchRing.residue (Γ) (K).C.ρ) = 0)
    (b : ℕ) (ha : ∀ n ≥ b, JetTargets m l ((K).C.residue (Nat.succ_pos n)) (A n)) :
    ReadTargets m l Δ := by
  obtain ⟨n, hn, hs⟩ := sameResidues_of_approximates h b
  exact (ha n hn).read hs hmin

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.sameResidues_of_approximates
#print axioms ECPoints.Conductor.HaarFinite.read_of_approximates
