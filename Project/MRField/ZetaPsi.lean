/-
Derived from OAI/NumberTheory/RankCircuits/Analytic/Zeta/Psi.lean
at OpenAI math 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
Modified for the prime-ideal sum with varying inertia degrees over totally
complex fields, without a normality assumption over the rationals.
See OpenAI-LICENSE.txt and OpenAI-SOURCE.txt.
-/
module

public import MRField.ZetaExplicit

/-! PNT difference quotients. -/

@[expose] public section

noncomputable section

namespace MRField.ZetaPrime

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Zeta


open Filter Set DirSeries Real
open scoped Topology

variable (K : Type*) [Field K] [NumberField K]

def psi (t : ℝ) := ∑ q ∈ through t, von K q

def err (t : ℝ) := ramps K (exp (-t)) - t

lemma psi_nonneg (t) : 0 ≤ psi K t :=
  Finset.sum_nonneg fun _ _ ↦ von_nonneg ..

lemma psi_mono : Monotone (psi K) := by
  intro t u h
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ von_nonneg ..)
  exact fun _ hq ↦ mem_through.mpr ((mem_through.mp hq).trans h)

lemma support (t u : ℝ) :
    exp (-t)*psi K t * (1 - exp (-u)) ≤ u + (err K (t+u) - err K t) := by
  let S := through (max t (t+u))
  have hs : through t ⊆ S := fun _ hq ↦ mem_through.mpr ((mem_through.mp hq).trans
    (le_max_left ..))
  have h :
      psi K t * (exp (-t) - exp (-(t+u))) + ramps K (exp (-t)) ≤
        ramps K (exp (-(t+u))) := by
    rw [psi, Finset.sum_mul, ramps_cut K _ t le_rfl,
      ramps_cut K _ (max t (t+u)) (by gcongr; exact le_max_right ..),
      ← Finset.sum_add_distrib]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs (fun q _ _ ↦
      mul_nonneg (von_nonneg K q) (le_max_right ..)))
    refine Finset.sum_le_sum fun q hq ↦ ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (von_nonneg K q)
    cash [exp_le_exp.mpr (neg_le_neg (mem_through.mp hq))]
  have he : exp (-(t+u)) = exp (-t) * exp (-u) := by rw [neg_add_rev, exp_add, mul_comm]
  cash unfold [err]

lemma quotient {t h δ : ℝ} (hp : 0 < h) (hs : h ≤ 1/2)
    (hu : |err K (t+h) - err K t| ≤ δ)
    (hl : |err K (t+ -h) - err K t| ≤ δ) :
    |exp (-t)*psi K t - 1| * h ≤ 2*(h^2+δ) := by
  have u := support K t h
  have l := support K t (-h)
  rw [neg_neg] at l
  have hu' := Real.norm_exp_sub_one_sub_id_le (by cash : ‖-h‖ ≤ 1)
  have hl' := Real.norm_exp_sub_one_sub_id_le (by cash : ‖h‖ ≤ 1)
  simp only [norm_neg, Real.norm_eq_abs, sq_abs] at hu' hl'
  generalize exp (-t) * psi K t = y at *
  rcases le_total 1 y with hy | hy
  · rw [abs_of_nonneg (by cash only [hy])]
    have hx : (y-1) * (1-exp (-h)) ≤ h^2+δ := by cash only [u,hu,hu']
    have he : h ≤ 2*(1-exp (-h)) := by cash only [hu',hp,hs]
    cash only [hx,he,hy,y-1]
  · rw [abs_of_nonpos (by cash only [hy])]
    have hx : (1-y) * (exp h-1) ≤ h^2+δ := by cash only [l,hl,hl']
    have he : h ≤ 2*(exp h-1) := by cash only [hl',hp,hs]
    cash only [hx,he,hy,1-y]



end MRField.ZetaPrime
