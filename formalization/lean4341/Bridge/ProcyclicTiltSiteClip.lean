import Bridge.ProcyclicTiltSiteCap
import Bridge.ProcyclicTiltApprox

/-!
# Averaging clipped original-history tails on disjoint silent fibres
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site
open Filter Finset
open scoped Topology Classical


open ECPoints.Drift ECPoints.PowerLocal.Conditioning

theorem decay_invariant {s t : List ℚ} (h : s.Perm t) : decay s = decay t := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [decay,decay,ih]
  | swap => simp only [decay]; ring
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

variable {Ω D Y : Type} [Fintype Ω] (r : Ω → ℕ)
    (good : Ω → Prop) (record : Ω → Y) (n : ℕ)

def observable (x : Ω) : ℝ := rate (cell record x) (high r good n)

theorem observed_le {x : Ω} {h : ℕ} {t : List ℚ} {B : Type} (W : Row B) {b : B}
    (perm : t.Perm W.t) (law : Exposure r good (t.map lower) h (cell record x))
    (charge : base^h ≤ W.cost b) : observable r good record n x ≤ capped W n b := by
  have valid : Selmer.Drift.Valid t := fun z hz => W.valid z (perm.mem_iff.mp hz)
  have h := exposure_cap valid law charge n
  unfold cap at h
  rw [decay_invariant (perm.map lower)] at h
  exact (Rat.cast_le (K := ℝ)).mpr h

theorem comparison (F : D → Set Ω) (R : Ω → Prop)
    (eq : ∀ i j, (F i ∩ F j).Nonempty → F i = F j)
    (cover : ∀ x, ¬ R x → ∃ i, x ∈ F i)
    {c : ℝ} (pos : 0 ≤ c)
    (caps : ∀ i, ∃ K : ↥(F i) → ℝ,
      (∀ y, 0 ≤ K y) ∧ (∀ y, ¬ R y.val → observable r good record n y.val ≤ K y) ∧
        ∑ y, K y ≤ Fintype.card ↥(F i) * c) :
    prob (fun x => n ≤ r x) ≤ c + prob R + prob (fun x => ¬ good x) := by
  have h := patch_bound (observable r good record n) F R c eq cover (fun x => by
    unfold observable
    exact_mod_cast (rate_bounds (cell record x) (high r good n)).2) pos caps
  unfold observable at h
  rw [← Rat.cast_sum,cells,ECPoints.Drift.mass,Rat.cast_natCast] at h
  have z : prob (high r good n) ≤ c + prob R := by
    simp only [prob,Nat.card_eq_fintype_card,Fintype.card_subtype]
    rw [← sub_le_iff_le_add,← sub_div]
    exact div_le_of_le_mul₀ (Nat.cast_nonneg _) pos (by linarith only [h])
  rw [rate_to_prob,rate_to_prob (fun x => ¬ good x)]
  rw [rate_to_prob] at z
  refine ((Rat.cast_le (K := ℝ)).mpr (rate_cut univ (fun x => n ≤ r x) good)).trans ?_
  rw [Rat.cast_add]
  exact add_le_add_left z _

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site.decay_invariant
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site.observed_le
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site.comparison
