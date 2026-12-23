import MRField.GridMass

/-!
# Dense finite products contain large compatible rectangles
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField.Sampling.Uniform
open Finset Function
open scoped Classical BigOperators
variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type} [∀ i, Fintype (X i)]
  {Ω : Type} [Fintype Ω] {V : Type}

variable {l : ℕ} [NeZero l] [∀ i, Nonempty (X i)]
  {P : (∀ i, X i) → Prop} {S : Finset I} {j : I}


variable {Γ : Type} [Fintype Γ] [Nonempty Γ] {ε τ : ℝ}

def monochrome (P : (∀ i, X i) → Prop) (c : (∀ i, X i) → Γ) (z : Grid X l) :=
  ∃ v, rectangle (fun w => P w ∧ c w = v) z

theorem colored (he : 0 < ε) (hp : Dense ε P) (c : (∀ i, X i) → Γ) :
    (ε / Fintype.card Γ) ^ (l ^ Fintype.card I) ≤ prob (monochrome (l := l) P c) := by
  obtain ⟨v,hv⟩ := choose_color (hp.prob_lt he.le) c
  refine (pow_le_pow_left₀ (by positivity) hv.le _).trans
    ((mass (l := l) _).trans ?_)
  exact prob_mono fun z hz => ⟨v,hz⟩

def separate (p : ∀ i, X i → V) (z : Grid X l) := ∀ i, Injective (p i ∘ z i)

omit [NeZero l] in
theorem avoid (p : ∀ i, X i → V)
    (h : ∀ i, prob (fun z : Fin l → X i => ¬ Injective (p i ∘ z)) ≤ τ) :
    prob (fun z : Grid X l => ¬ separate p z) ≤ Fintype.card I * τ := by
  refine any_failure (fun i z => ¬ Injective (p i ∘ z)) _ ?_ h
  intro z hz
  exact not_forall.mp hz

theorem find_grid (he : 0 < ε) (hp : Dense ε P) (c : (∀ i, X i) → Γ)
    (p : ∀ i, X i → V)
    (h : ∀ i, prob (fun z : Fin l → X i => ¬ Injective (p i ∘ z)) ≤ τ)
    (hs : (Fintype.card I : ℝ) * τ < (ε / Fintype.card Γ) ^ (l ^ Fintype.card I)) :
    ∃ z : Grid X l, monochrome P c z ∧ separate p z := by
  obtain ⟨z,hz,ha⟩ := good_exists ((avoid p h).trans_lt (hs.trans_le (colored he hp c)))
  exact ⟨z,hz,not_not.mp ha⟩

end MRField.Sampling.Uniform
#print axioms MRField.Sampling.Uniform.find_grid
