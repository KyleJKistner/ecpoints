import MRField.NearLaw
import MRField.RoomToSpare

/-!
# The same prime pool for all old histories

The bound holds for every nonempty subset of the target, with no
lower bound on the proportion of that subset in the target group.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical
namespace Sites
open Finset Frobenius Real
open scoped BigOperators

open Prime.PIT Local IntermediateField Euler Sampling
open OAI.NumberTheory.RankCircuits.PNT ZetaPrime
variable {L : IntermediateField ℚ ℂ} [NumberField L]
  {G : Type} [Group G] [Fintype G] {ρ : GK L →* G} {R R' : Finset Nat.Primes}
  {N i j : ℕ} [NeZero N] {U Y u z D X κ : ℝ}


def tolerance (L : IntermediateField ℚ ℂ) [NumberField L] (i : ℕ) :=
  8 * width i + scale L / 2^i

theorem normalized_many {Ω V : Type} [Fintype Ω] {q : Ω → V}
    (h : Law q Y (width i) κ) (hU : U ≤ Y) (ha : Ample U D i)
    (B : Finset V) (hb : B.Nonempty) :
    D^i ≤ κ * Nat.card {w : Ω // q w ∈ B} := by
  obtain ⟨hy,hs⟩ := ha Y hU
  have hc : 1 ≤ (B.card:ℝ) := by exact_mod_cast card_pos.mpr hb
  apply le_of_mul_le_mul_left _ (log_pos hy)
  exact hs.trans ((div_le_div_of_nonneg_right
    (le_mul_of_one_le_right (mul_nonneg (width_pos _).le (zero_lt_one.trans hy).le) hc)
    (by norm_num : (0:ℝ) ≤ 2)).trans
    (h B hb (fun _ => 0) (fun _ => ⟨le_rfl,zero_le_one⟩)).1)

theorem restore_scaled (d : Avoid L R) (e : Avoid L R') (hs : R ⊆ R')
    (q : GK L →* G) (B : Finset G) (f : G → ℝ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) :
    let v := rate N * aggregate (traceOf q d : Trial L G N R u z → G) B f -
      rate N * aggregate (traceOf q e : Trial L G N R' u z → G) B f
    0 ≤ v ∧ v ≤ R'.card * (scale L * Fintype.card G) := by
  have h : ∀ y, 0 ≤ gate B f y ∧ gate B f y ≤ 1 := by
    intro y
    simp only [gate]
    split
    · exact hf _
    · exact ⟨le_rfl,zero_le_one⟩
  have hr := Frobenius.restore (N := N) (u := u) (t := z) q _ h hs
  rw [joint_total q d,joint_total q e] at hr
  exact hr

theorem restore_counts (d : Avoid L R) (e : Avoid L R') (hs : R ⊆ R')
    (q : GK L →* G) (B : Finset G) :
    let v := rate N * Nat.card {x : Trial L G N R u z // traceOf q d x ∈ B} -
      rate N * Nat.card {x : Trial L G N R' u z // traceOf q e x ∈ B}
    0 ≤ v ∧ v ≤ R'.card * (scale L * Fintype.card G) := by
  have h := restore_scaled (N := N) (u := u) (z := z) d e hs q B
    (fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩)
  simp only [aggregate_count] at h
  exact h

theorem allowance {m : ℝ} (hr : (R'.card:ℝ) ≤ D^i)
    (hg : (Nat.card G : ℝ) ≤ D^i) (hy : (2*D^2)^i ≤ m) :
    R'.card * (scale L * Fintype.card G) ≤ (scale L / 2^i) * m := by
  have hl := scale_pos L
  rw [Nat.card_eq_fintype_card] at hg
  calc
    _ ≤ D^i * (scale L * D^i) :=
      mul_le_mul hr (mul_le_mul_of_nonneg_left hg hl.le) (by positivity)
        ((Nat.cast_nonneg _).trans hr)
    _ = (scale L / 2^i) * (2*D^2)^i := by
      rw [mul_pow,← pow_mul,mul_comm 2,pow_mul]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hy (by positivity)

end Sites
end MRField
#print axioms MRField.Sites.restore_counts
