import MRChecks.Fourier
import MRChecks.Approximation

/-!
# From scalar prime tests to a finite masked experiment

For one history take G to be the Frobenius restrictions compatible
with the *designated* column. For other columns use those same rows
and zero in a cell when the two restrictions cannot occur together.
No uniform lower bound on the probabilities of the histories is used.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Columns
open Finset MRChecks.Fourier MRChecks.Masked MRChecks.Sampling
open scoped BigOperators

structure Column (G : Type) [Fintype G] (δ : ℝ) where
  A : Type
  [add : AddCommGroup A]
  [fin : Fintype A]
  empirical : G → A → ℝ
  model : G → A → ℝ
  chosen : A
  err : ℝ
  scalar : Control empirical model err
  nonneg : ∀ g a, 0 ≤ empirical g a
  nonempty : 0 < weight model chosen
  constant : ∀ g h, model g chosen = model h chosen
  small : Fintype.card G * err < weight model chosen
  cost : 2 * (Fintype.card G * err) ≤ δ * weight model chosen

attribute [instance] Column.add Column.fin

variable {δ : ℝ} {G : Type} [Fintype G] (c : Column G δ)

def post (g : G) := law c.empirical c.chosen g

theorem possible : 0 < weight c.empirical c.chosen :=
  (conditioned _ _ _ _ c.scalar c.nonneg c.small).1

theorem uniform (g : G) :
    law c.model c.chosen g = 1 / (Fintype.card G : ℝ) := by
  have h : weight c.model c.chosen = (Fintype.card G : ℝ) * c.model g c.chosen := by
    unfold weight
    rw [sum_congr (s₂ := univ) (g := fun _ => c.model g c.chosen) rfl
      (fun j _ => c.constant j g)]
    simp
  have ne : (Fintype.card G : ℝ) ≠ 0 := by
    let _ : Nonempty G := ⟨g⟩
    positivity
  unfold law
  rw [div_eq_div_iff c.nonempty.ne' ne, one_mul, h, mul_comm]

theorem close :
    (∑ g, |post c g - 1 / (Fintype.card G : ℝ)|) ≤ δ := by
  have hv := (conditioned _ _ _ _ c.scalar c.nonneg c.small).2
  simp_rw [uniform] at hv
  exact hv.trans ((div_le_iff₀ c.nonempty).mpr c.cost)

variable {ι : Type} [Fintype ι] {p : ℕ} [Fact p.Prime]

/-- We sum with the original history masses. A model indexed by a
dependent sum allows different Galois groups in different histories. -/
theorem combine (types : ι → Type) [∀ i, Fintype (types i)]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (size : (∑ i, w i) ≤ 1)
    (hd : 0 ≤ δ) (col : ∀ i, Column (types i) δ)
    (actual ideal : Sigma types → ℝ)
    (a : ∀ i g, actual ⟨i,g⟩ = w i * post (col i) g)
    (b : ∀ i g, ideal ⟨i,g⟩ = w i / (Fintype.card (types i) : ℝ)) :
    (∑ h, |actual h - ideal h|) ≤ δ := by
  apply le_trans _ (Conditioning.mixture w (fun i => post (col i))
    (fun i _ => 1 / (Fintype.card (types i) : ℝ)) hd hw size (fun i => close (col i)))
  apply le_of_eq
  refine sum_congr rfl ?_
  rintro ⟨i,g⟩ _
  simp only [a,b,mul_one_div]

/-- This is the finite supply used by Approximation.trials. Large fields
enter through the group of readings only. A single bounded-quotient
estimate for each scalar character suffices. -/
theorem experiment (T : Trial p) (L : ι → Law p)
    [DecidableEq (mixture L).Ω] (read : Input T → Option (mixture L).Ω)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (size : (∑ i, w i) ≤ 1)
    (hd : 0 ≤ δ) (col : ∀ i, Column (L i).Ω δ)
    (a : ∀ i g, frequency T (mixture L) read ⟨i,g⟩ = w i * post (col i) g)
    (b : ∀ i g, (L i).prob g = w i / (Fintype.card (L i).Ω : ℝ))
    (mark : ∀ x s, read x = some s → T.label x = (mixture L).label s)
    (scores : ∀ x s, read x = some s → T.residual x = (mixture L).score s)
    (r : ℝ) (bad : (𝔼 x, |discard T (mixture L) read x|) ≤ r + δ) :
    Approximation.FiniteTest p T.dirs.length (correlation T) r δ := by
  refine ⟨T,mixture L,inferInstance,read,rfl,rfl,mark,scores,bad,?_⟩
  exact combine (fun i => (L i).Ω) w hw size hd col
    (frequency T (mixture L) read) (mixture L).prob a b

end MRChecks.Columns
#print axioms MRChecks.Columns.experiment
