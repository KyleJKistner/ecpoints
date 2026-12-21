import Bridge.PowerResampleFibre

/-!
# Two restrictions, one loss of mass

The retained marked data may omit exceptional points both before and
after the uniform replacement. The two losses telescope. No positive
lower bound for the mass of an individual row is needed.
-/

noncomputable section
set_option autoImplicit false

namespace ECPoints.Resample
open Selmer.Support
open scoped Classical

variable {A B : Type*} [Fintype A] [Fintype B]
  (μ : A → ℚ) (f : A → B) (ν : B → ℚ)

def Fits : Prop := ∀ y, atoms μ f y ≤ ν y

variable {μ f ν}

omit [Fintype B] in
theorem fits_of_injective (hn : ∀ y, 0 ≤ ν y) (hi : Function.Injective f)
    (hw : ∀ x, μ x ≤ ν (f x)) : Fits μ f ν := by
  intro y
  by_cases h : ∃ a, f a = y
  · obtain ⟨a,rfl⟩ := h
    simpa [atoms,mass,hi.eq_iff] using hw a
  · have hh (a) : f a ≠ y := fun e => h ⟨a,e⟩
    simpa [atoms,mass,hh] using hn y

theorem Fits.total (h : Fits μ f ν) : ∑ a, μ a ≤ ∑ b, ν b := by
  rw [← total_atoms μ f]
  exact Finset.sum_le_sum fun b _ => h b

theorem Fits.bound (h : Fits μ f ν) (P : B → Prop) :
    mass ν P ≤ mass μ (P ∘ f) + ((∑ b, ν b) - ∑ a, μ a) := by
  rw [regroup,← total_atoms μ f,mass,mass,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  by_cases hb : P b <;> simp only [hb,↓reduceIte] <;> linarith only [h b]

variable {D : Type} [Fintype D] {L : D → Type} [∀ d, Fintype (L d)]
  [∀ d, Nonempty (L d)] (r : ∀ d, Fibre (L d))

theorem same_total : ∑ y, fresh r y = ∑ x, old r x := by
  simpa [mass] using marginal r (fun _ => True)

theorem two_cuts {e : Before r → B} {g : A → After r}
    (pre : Fits (old r) e ν) (post : Fits μ g (fresh r)) (P : B → Prop)
    (Q : ∀ d, L d → Prop)
    (hp : ∀ x, P (e x) ↔ Q x.1 ((r x.1).read x.2)) :
    mass ν P ≤ mass μ (fun a => Q (g a).1 (g a).2.2) +
      ((∑ b, ν b) - ∑ a, μ a) + ∑ d, (r d).cost := by
  have h₁ := pre.bound P
  have h₂ := post.bound (fun y => Q y.1 y.2.2)
  have h₃ := (abs_le.mp (joint r Q)).2
  have eq : P ∘ e = fun x => Q x.1 ((r x.1).read x.2) := funext fun x => propext (hp x)
  rw [eq] at h₁
  rw [same_total] at h₂
  simp only [Function.comp_def] at h₂
  linarith only [h₁,h₂,h₃]

end ECPoints.Resample
#print axioms ECPoints.Resample.fits_of_injective
#print axioms ECPoints.Resample.two_cuts
