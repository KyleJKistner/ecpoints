import TestConverse
import FiniteCupAudit

/-!
# Size of the connecting kernel and the number of compact tests

This is the converse direction to the finite certificate theorem.
The Euler inequality and injectivity of the compact cup force the local
image to have at least half dimension. The number of necessary defect
tests is the rank of the degree-two restriction kernel.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace Selmer.ArithDual.Audit
open Module LinearMap

section
variable {k U V X Y D : Type*} [Field k]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup D] [Module k D]

theorem half_euler [FiniteDimensional k X] [FiniteDimensional k U]
    [FiniteDimensional k V] [FiniteDimensional k Y]
    (δ : X →ₗ[k] D) (π : D →ₗ[k] U) (r : U →ₗ[k] V)
    (chain : range δ ≤ ker π) (lift : ker r ≤ range π)
    (c : D →ₗ[k] Y →ₗ[k] k) (hc : Function.Injective c)
    (euler : 2 * (finrank k Y + finrank k V) ≤ 2 * finrank k U + finrank k X) :
    finrank k X ≤ 2 * finrank k (ker δ) := by
  let e := dualEquiv k Y
  have hi : Function.Injective (e.symm.toLinearMap ∘ₗ c) := e.symm.injective.comp hc
  letI := Module.Finite.of_injective _ hi
  have h₁ := LinearMap.finrank_le_finrank_of_injective hi
  have h₂ := δ.finrank_range_add_finrank_ker
  have h₃ := Submodule.finrank_mono chain
  have h₄ := Submodule.finrank_mono lift
  have h₅ := π.finrank_range_add_finrank_ker
  have h₆ := r.finrank_range_add_finrank_ker
  have h₇ := (range r).finrank_le
  omega

end

open Filter Primitive Boundary Bar ResidualRows ContinuousFibre
  ContinuousTail ResidualSplitting ScalarRealization.Compact Subcomplex
open ContinuousTail.Extension
variable {k W Γ S : Type*} [Field k] [AddCommGroup W] [Module k W] [Group Γ]
  {N : Γ → Filter Γ} {A : Sites Γ S} {L : Γ →* Module.End k W}
  {O : ∀ v, A.D v → Filter (A.D v)} (G : Diagram A L N O)
  [StarRing k] [TrivialStar k] {f : Translation.Form k W} {χ : Γ →* k}
  (sim : ∀ g x y, f.pair (L g x) (L g y) = χ g * f.pair x y)
  {tr : A.Top k →ₗ[k] k} (kill : Descends A χ tr N O)

section Place
open ScalarRealization
variable (act : LC₁ N L) (H : Conditions χ N)

def LocalTable (I : H.H2 →ₗ[k] k) : Prop :=
  ∃ (m : ℕ) (x y : Fin m → placeCycles L N),
    (∀ i j, I (H.cls (localCycle act sim (x i) (y j))) = if i = j then 1 else 0) ∧
    finrank k (PlaceH1 L N) ≤ m

theorem local_iff [FiniteDimensional k (PlaceH1 L N)] (I : H.H2 →ₗ[k] k)
    (hi : Function.Injective I) :
    Function.Injective (localCup act H sim) ↔ LocalTable sim act H I := by
  constructor
  · intro e
    have h : Function.Injective (post I (localCup act H sim)) := by
      intro x y he
      apply e
      apply LinearMap.ext
      exact fun z => hi (LinearMap.congr_fun he z)
    obtain ⟨u,v,hp⟩ := tests_full _ h
    choose x hx using fun i => (placeBoundaries L N).mkQ_surjective (u i)
    choose y hy using fun i => (placeBoundaries L N).mkQ_surjective (v i)
    refine ⟨_,x,y,fun i j => ?_,le_rfl⟩
    have h' := hp i j
    rw [← hx,← hy] at h'
    exact h'
  · rintro ⟨m,x,y,e,h⟩
    exact local_of_matrix sim act H I x y e (by simpa using h)
end Place

def ImageTable : Prop :=
  ∃ (m : ℕ) (x : Fin m → placeCycles L N) (y : Fin m → LocalH1 A L O),
    (∀ i j, localAdjoint G.action kill sim (localized G (x i)) (y j) =
       if i = j then 1 else 0) ∧
    finrank k (LocalH1 A L O) ≤ 2*m

def DefectTable : Prop :=
  ∃ (m : ℕ) (x : Fin m → CompactH2 G) (y : Fin m → placeCycles L N),
    (∀ j, localized G (y j) = 0) ∧
    (∀ i j, traced G kill sim (x i) ((placeBoundaries L N).mkQ (y j)) =
      if i = j then 1 else 0) ∧
    finrank k (ker (restrictionH2 G)) ≤ m

variable [FiniteDimensional k (LocalH1 A L O)] [FiniteDimensional k (H2 G)]
  (tate : Function.Injective (localAdjoint G.action kill sim))

include tate in
theorem compact_sufficient (a : ImageTable G sim kill) (b : DefectTable G sim kill) :
    Function.Injective (compactCup G sim) := by
  obtain ⟨_,u,v,ev,half⟩ := a
  obtain ⟨_,x,y,hy,hp,full⟩ := b
  exact compact_of_tests G sim kill tate
    (half_of_tests G sim kill u v ev (by simpa using half))
    x y hy hp (by simpa using full)

end Selmer.ArithDual.Audit
#print axioms Selmer.ArithDual.Audit.local_iff
#print axioms Selmer.ArithDual.Audit.compact_sufficient
