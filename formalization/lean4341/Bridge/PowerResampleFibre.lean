import Bridge.PowerResampleJoint

/-!
# Uniform replacement with varying supports and error budgets

Each row fixes the retained data. A label vector can have a different
length in each row. All weights include the mass of the row itself.
-/

noncomputable section
set_option autoImplicit false
namespace ECPoints.Resample
open Selmer.Support
open scoped Classical

structure Fibre (L : Type) [Fintype L] where
  Ω : Type
  [sample : Fintype Ω]
  μ : Ω → ℚ
  pos : ∀ ω, 0 ≤ μ ω
  read : Ω → L
  center : ℚ
  δ : ℚ
  nonneg : 0 ≤ δ
  rms : ∑ z, (atoms μ read z - center)^2 ≤ (Fintype.card L : ℚ) * δ^2

attribute [instance] Fibre.sample

namespace Fibre
variable {L : Type} [Fintype L]

def of_atoms {Ω : Type} [Fintype Ω] (μ : Ω → ℚ) (pos : ∀ ω, 0 ≤ μ ω)
    (read : Ω → L) (c δ : ℚ) (hn : 0 ≤ δ)
    (error : ∀ z, |atoms μ read z - c| ≤ δ) : Fibre L where
  Ω := Ω
  μ := μ
  pos := pos
  read := read
  center := c
  δ := δ
  nonneg := hn
  rms := rms_of_atoms _ error

variable (f : Fibre L)

abbrev Draw := f.Ω × L
def weight (x : f.Draw) := product L f.μ x
def cost : ℚ := Fintype.card L * f.δ / 2

theorem err (P : L → Prop) :
    |mass f.μ (P ∘ f.read) - mass f.weight (P ∘ Prod.snd)| ≤ f.cost :=
  compare_rms f.μ f.read f.nonneg f.rms P

theorem unchanged [Nonempty L] (P : f.Ω → Prop) :
    mass f.weight (P ∘ Prod.fst) = mass f.μ P :=
  first f.μ P

end Fibre

variable {D : Type} [Fintype D] {L : D → Type} [∀ d, Fintype (L d)]
  (f : ∀ d, Fibre (L d))

abbrev Before := Σ d, (f d).Ω
abbrev After := Σ d, (f d).Draw

def old (x : Before f) := (f x.1).μ x.2
def fresh (x : After f) := (f x.1).weight x.2
def forget (x : After f) : Before f := ⟨x.1,x.2.1⟩

omit [Fintype D] in
theorem fresh_nonneg (x : After f) : 0 ≤ fresh f x :=
  product_nonneg _ (f x.1).pos x.2

theorem marginal [∀ d, Nonempty (L d)] (P : Before f → Prop) :
    mass (fresh f) (P ∘ forget f) = mass (old f) P := by
  unfold mass
  rw [Fintype.sum_sigma,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun d _ => ?_
  exact (f d).unchanged (fun ω => P ⟨d,ω⟩)

theorem joint (P : ∀ d, L d → Prop) :
    |mass (old f) (fun x => P x.1 ((f x.1).read x.2)) -
      mass (fresh f) (fun x => P x.1 x.2.2)| ≤ ∑ d, (f d).cost := by
  unfold mass
  rw [Fintype.sum_sigma,Fintype.sum_sigma,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  exact (f d).err (P d)

end ECPoints.Resample

#print axioms ECPoints.Resample.marginal
#print axioms ECPoints.Resample.joint
