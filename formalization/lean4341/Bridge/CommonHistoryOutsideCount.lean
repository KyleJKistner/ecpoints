import Bridge.CommonHistoryOutsidePack

/-!
# Uniform counting comparison for the outside height
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7900

namespace ECPoints.Conductor.HaarFinite.Outside
open ECPoints.Statement ECPoints.PowerLocal Tame
open OAI.NumberTheory.RankCircuits.XL North
open Function Filter
open scoped Classical Topology

variable {G : Type} [CommGroup G] [Fintype G] {X : ℝ}
  (p : Nat.Primes) (T : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)

include hp hG in
theorem tame_le (X : ℝ) :
    Nat.card (Sample G {p} X) ≤ Nat.card (Characters G X) := by
  let : Finite (Characters G X) := finite_characters p hp hG X
  refine Nat.card_le_card_of_injective
    (fun x => ⟨assemble x,assemble_bounded x⟩) ?_
  intro x y he
  exact assemble_ext x (fun q => congrArg (fun f : Characters G X => Tame.read f.val q) he)

def overhead : ℝ := 2 * Nat.card (Extras p T G (Tame.level p hG))

theorem overhead_nonneg : 0 ≤ overhead p T hG := by
  unfold overhead
  positivity

include hp

theorem count_le (X : ℝ) :
    Nat.card (sample p T G X) ≤
      Nat.card (Extras p T G (Tame.level p hG)) * Nat.card (Characters G X) := by
  have h := Nat.card_le_card_of_injective _ (pack p T hp hG X).injective
  rw [Nat.card_prod] at h
  exact h.trans (Nat.mul_le_mul_left _ (tame_le p hp hG X))

/-- The comparison holds for the whole family, with no local factors
removed from the marked sample and no restriction on its inertia at T. -/
theorem ratio [Nontrivial G] :
    ∀ᶠ X : ℝ in atTop, (Nat.card (sample p T G X) : ℝ) ≤
      overhead p T hG * (Nat.card (MarkedSpace G X) : ℝ) := by
  have h := (marked_density p hp hG).eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))
  filter_upwards [h,total_pos p hp hG] with X hx ht
  have hl : 1/2 < (Nat.card (MarkedSpace G X) : ℝ) / total p hG X := hx
  have hb : (Nat.card (Characters G X) : ℝ) ≤ 2 * (Nat.card (MarkedSpace G X) : ℝ) := by
    rw [all_card p hp hG]
    change total p hG X ≤ _
    linarith [(lt_div_iff₀ ht).mp hl]
  have hn := Nat.cast_le (α := ℝ) |>.mpr (count_le p T hp hG X)
  rw [Nat.cast_mul] at hn
  refine hn.trans ((mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans_eq ?_)
  unfold overhead
  ring

#print axioms ratio

end ECPoints.Conductor.HaarFinite.Outside
