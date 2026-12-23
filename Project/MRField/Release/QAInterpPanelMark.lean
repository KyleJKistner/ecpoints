import MRField.Release.QAInterpCutMark

/-! The mark hypotheses follow from the patched panel, the coefficient
inclusion, and the same vertex conditions used for interpolation.
The reference value is taken at the base vertex alone. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6400
namespace QAInterp
open MRField MRField.Sampling MRField.Orbit MRChecks.Power
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Finset
open scoped Classical
open Primes Ray Auxiliary Primes.Cells Experiment.Axes.Panel

variable {k : Type} [Field k] [NumberField k] {p m t l M n d : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (F : r.Panel e.event)
  (j : Fin l) (ht : t ≤ m) (E : ByOption F)
  (Y : F.Matrix M) (u v : Fin l → Fin M) (J' : Finset (Fin l)) (side : Bool)
  {V : Type} [AddCommGroup V] [Module (Coeff.O p t) V]
  {ρ : SAV.GK k →* Module.End (Coeff.O p t) V}
  {z : Finset (Fin l) → SAV.GK k → V} {shift : V}

local notation "G₀" => matrixGrid F j ht Y
local notation "D" => insert j J'
local notation "π" => Coeff.pi p t
local notation "D₀" => patch (tameMarks k) F E Y
local notation "τ" => atMarks D₀ F Y

theorem mark_from_panel (T : Cut G₀ u v side ρ z shift j J')
    (reserve : bad A p ⊆ s.S) (ok : NormalOptions F ht E)
    (apart : ∀ i, Function.Injective (F.prime ∘ Y i))
    (inc : V →ₗ[Coeff.O p t] Trace A p t) (inj : Function.Injective inc)
    (action : ∀ g y, inc (ρ g y) = actionOn A p t g (inc y))
    (list : Fin d → SAV.GK k)
    (mono : ∀ H ⊂ D, Mono π τ list u v H z n)
    (absent : ∀ S ⊂ D, ∀ i a, vertex u v S i ≠ a → z S (τ i a) = 0)
    (i : Fin l) (a : Fin M) :
    T.Marked i a (τ i a) (Submodule.Quotient.mk (z ∅ (τ i (u i))) : Dig π n V) := by
  have quiet := panel_quiet A D₀ F reserve
  refine ⟨inj ?_,?_,?_⟩
  · rw [action]
    exact quiet_rep A (τ i a) (quiet _ (prime_out F (Y i a))) (inc shift)
  · intro S hs ha
    subst a
    refine ⟨congrArg (actSign p t side)
      (patch_active F j ht E Y (tameMarks k) ok apart (vertex u v S) i),?_⟩
    have h₀ : vertex u v ∅ i = u i := by simp [vertex]
    have h := congrFun (congrArg Prod.fst (mono S hs S (Finset.Subset.refl _) ∅
      (empty_subset _))) i
    simp only [color,h₀] at h
    exact h
  intro S hs ha
  have loc := panel_local D₀ F j ht (F.corner Y u) side quiet Y apart u v S
  exact ⟨(congrArg Inv.inv (loc.2.2 i a ha).2).trans inv_one,absent S hs i a ha⟩

end QAInterp
#print axioms QAInterp.mark_from_panel
