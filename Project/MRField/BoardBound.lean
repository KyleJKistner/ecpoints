import MRField.RankBoard

/-! # Reduction of the residual tail bound to failure at one new place -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace MRField.Ambient
open SAV Isogeny Orbit Change
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
  {p a l : ℕ} [hp : Fact p.Prime]
  (N : Candidates A p a l)
open Sampling Sampling.Uniform MRChecks.Quotas Finset Function
variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type} [∀ i, Fintype (X i)]
  [∀ i, Nonempty (X i)]

namespace Board
variable {N} (R : Board N X) (B : ℕ) (P : Bounds)

def Strikes (P : Bounds) :=
  ∀ H u j, j ∉ u → R.live j → ∀ x,
    P.M + (R.out H + ∑ i ∈ u, (R.w H i : ℝ)) + P.D ≤ R.score H u x →
    (∀ V : Block N, V.H < H.H → P.M + R.score V u x ≤ (R.score H u x : ℝ)) →
    prob (R.bad H u j x) ≤ tolerance P

def dimension (H : Block N) := Nat.card H.H

variable [Fintype (Block N)]

def below (H : Block N) := univ.filter (fun V : Block N => V.H < H.H)

structure Ready : Prop where
  sufficient : Margins B P R.w R.split R.out
  bounded : ∀ H i, |R.w H i| ≤ B
  initial : ∀ H x, (baseSize N H : ℝ) + (stepSize A p a : ℝ) * (R.s ∅ x).card ≤
    P.R * Fintype.card I + P.D
  step : (stepSize A p a : ℝ) ≤ P.D
  deep : Nat.card N.parameter.ker < P.depth
  branches : Fintype.card (Block N) ≤ P.branches

theorem bound (h : R.Ready B P) (h' : R.Strikes P) (b : ℕ) :
    prob (fun x => b ≤ R.score (full N) univ x) * ((b : ℝ)+1) ≤
      cap (Block N) B P := by
  have d : DiscreteTests B P R.w R.split R.out R.score dimension below (full N) := by
    refine ⟨h.sufficient,h.bounded,h.deep,?_,?_,?_,?_,R.prior,?_⟩
    · intro H V hv
      have := block_finite N H
      exact AddSubgroup.card_lt_of_lt (mem_filter.mp hv).2
    · intro H
      exact (card_le_univ _).trans h.branches
    · intro H x
      refine le_trans ?_ (h.initial H x)
      exact_mod_cast start N H (R.θ x) (R.s ∅ x)
    · intro H u j hj x
      exact le_trans (Nat.cast_le.mpr (R.inc H u j hj x))
        (by rw [Nat.cast_add];exact add_le_add le_rfl h.step)
    intro H u j hj x hc hl
    by_cases live : R.live j
    · refine le_trans (prob_mono (Q := R.bad H u j x) (fun y hy => Classical.byContradiction fun hb =>
        hy (R.tested H u j hj x y (fun _ => hb)))) ?_
      exact h' H u j hj live x hc (fun V hv => hl V (mem_filter.mpr ⟨mem_univ _,hv⟩))
    have h₀ (y : X j) := R.tested H u j hj x y (fun h => (live h).elim)
    simpa [prob,h₀] using (tol_pos P).le
  exact d.bound b

end Board
end MRField.Ambient
#print axioms MRField.Ambient.Board.bound
