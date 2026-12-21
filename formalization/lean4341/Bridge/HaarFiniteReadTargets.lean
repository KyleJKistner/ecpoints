import Bridge.HaarFiniteReadAt

/-!
# From the mixed arithmetic identity to the finite matrix test

One equality in the truncated square-free polynomial ring per selected
array gives the full coefficient identity through degree j. Using just
its top degree supplies the residual matrix pattern for cancellation.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 340000
set_option maxRecDepth 7900

namespace ECPoints.Conductor.HaarFinite

open Selmer.SwitchRing Selmer.Difference ReadRing
open ECPoints.Statement
open scoped Classical

variable {p : Nat.Primes} {k d j l m : ℕ} {I : Type} [Fintype I] [DecidableEq I]
local notation "K" => Coef.standard p.val k
local notation "N" => p.val ^ (k + 1)
local notation "Γ" => Selmer.SwitchRing.Switches I (N)
local notation "β" => ReadRing.base (ZMod p.val) (Fin j × Fin l) j
local notation "t" => ReadRing.variableAt (ZMod p.val) (Fin j × Fin l) j

theorem readArray_entry_iff (u : Fin j × Fin l ↪ I)
    (a : GroupRing (CycloRing p k) (Γ)) (v : ZMod p.val) :
    readArray p k u a = ∑ h, (∏ i, (t) (i, h)) * (β) v ↔
      ∀ T : Finset (Fin j × Fin l), T.card ≤ j →
        squareCoeff (fun g => (K).C.ρ (coeff a g))
          (fun g i h => switchPowers g (u (i, h))) T = columnCoeff v T := by
  have he : (∑ h, (∏ i, (t) (i, h)) * (β) v) =
      polynomial j (columnCoeff (I := Fin j) (H := Fin l) v) := by
    rw [polynomial, column_expansion]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [readArray_polynomial, he, polynomial_eq_iff]

/-- The mixed identity on one injection, stated for the actual group-ring
matrix. It prescribes the complete columns and kills lower degrees. -/
def ReadPattern (Δ : SwitchMatrix p k d I) (u : Fin j × Fin l ↪ I)
    (V : ResidualMatrix p d) : Prop :=
  Δ.map (readArray p k u) = ∑ h, (∏ i, (t) (i, h)) • V.map (β)

theorem readPattern_iff (Δ : SwitchMatrix p k d I) (u : Fin j × Fin l ↪ I)
    (V : ResidualMatrix p d) :
    ReadPattern Δ u V ↔
      ∀ T : Finset (Fin j × Fin l), T.card ≤ j →
        matrixCoeff (residueCoefficients Δ)
          (fun g i h => switchPowers g (u (i, h))) T =
          ∑ h, if T = graph (fun _ : Fin j => h) then V else 0 := by
  constructor
  · intro h T hT
    ext r s
    have he := congrArg (fun M => M r s) h
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at he
    have hcoeff := (readArray_entry_iff u (Δ r s) (V r s)).mp he T hT
    simpa only [matrixCoeff, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.ite_apply, Matrix.zero_apply, squareCoeff, columnCoeff, residueCoefficients,
      switchCoeff, Matrix.of_apply, mul_comm] using hcoeff
  · intro h
    unfold ReadPattern
    ext r s
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    apply (readArray_entry_iff u (Δ r s) (V r s)).mpr
    intro T hT
    have he := congrArg (fun M => M r s) (h T hT)
    simpa only [matrixCoeff, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.ite_apply, Matrix.zero_apply, squareCoeff, columnCoeff, residueCoefficients,
      switchCoeff, Matrix.of_apply, mul_comm] using he

theorem ReadPattern.residual {Δ : SwitchMatrix p k d I}
    {u : Fin j × Fin l ↪ I} {V : ResidualMatrix p d} (h : ReadPattern Δ u V) :
    ResidualPattern (residueCoefficients Δ) (fun g i a => switchPowers g (u (i, a))) V :=
  fun T hT => (readPattern_iff Δ u V).mp h T hT.le

/-- One selected array per target, with the same integral matrix throughout. -/
def ReadTargets (m l : ℕ) (Δ : SwitchMatrix p k d I) : Prop :=
  ∀ w : Target d m, ∃ u : Fin w.order × Fin l ↪ I, ReadPattern Δ u (w.matrix p)

theorem ReadTargets.residual {Δ : SwitchMatrix p k d I} (h : ReadTargets m l Δ) :
    ResidualTargets m l Δ := by
  intro w
  obtain ⟨u, hu⟩ := h w
  exact ⟨u, hu.residual⟩

theorem ReadTargets.arrays {Δ : SwitchMatrix p k d I} (h : ReadTargets m l Δ)
    (Y : (I → Bool) → SkewHerm p k d)
    (hY : ∀ b, (Y b).1 = Δ.map (specialize (K).C.root (bitExponents p k b))) :
    ElementaryArrays l (fun b => skewHermQuot p k d m (Y b)) :=
  elementaryArrays_of_switchMatrix Δ Y hY h.residual

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.readArray_entry_iff
#print axioms ECPoints.Conductor.HaarFinite.readPattern_iff
#print axioms ECPoints.Conductor.HaarFinite.ReadPattern.residual
#print axioms ECPoints.Conductor.HaarFinite.ReadTargets.residual
#print axioms ECPoints.Conductor.HaarFinite.ReadTargets.arrays
