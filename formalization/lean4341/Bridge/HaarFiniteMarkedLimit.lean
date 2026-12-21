import Bridge.HaarFiniteOntoDensity
import Bridge.HaarFiniteSieve

/-!
# Uniform transfer of bounded tests and the exact normalization

The error bound applies to every event and every bounded statistic
without a growth condition on the number of possible events.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 8200

namespace ECPoints.Conductor.HaarFinite.Tame
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement ECPoints.PowerLocal
open Function Filter ECPoints.PowerLocal.Conditioning
open scoped Classical Topology BigOperators

variable {G : Type} [CommGroup G] [Fintype G] {X : ℝ}

variable (p : Nat.Primes) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)

def total (p : Nat.Primes) (hG : IsPGroup p.val G) (X : ℝ) : ℝ :=
  ∑ w : Choices p (level p hG) G, D_sum G {p} (X / (cost w : ℝ))

include hp hG in
theorem total_pos [Nontrivial G] : ∀ᶠ X in atTop, 0 < total p hG X := by
  filter_upwards [(marked_sieve G p hp hG).nonempty] with X hx
  obtain ⟨φ,hφ⟩ := hx
  have : Nonempty (Characters G X) := ⟨removeMark p hp hG ⟨φ,hφ⟩⟩
  have : Finite (Characters G X) := finite_characters p hp hG X
  rw [total,← all_card p hp hG]
  exact Nat.cast_pos.mpr Nat.card_pos

include hp hG in
theorem total_split (X : ℝ) :
    (Nat.card (MarkedSpace G X) : ℝ) +
      Nat.card {f : Characters G X // ¬onto f} = total p hG X := by
  have : Finite (Characters G X) := finite_characters p hp hG X
  let e := Equiv.sumCompl (fun f : Characters G X => onto f)
  rw [total,← all_card p hp hG,← Nat.card_congr e,Nat.card_sum,Nat.cast_add,
    Nat.card_congr (markedEquiv p hp hG X)]

include hp hG in
theorem marked_density [Nontrivial G] :
    Tendsto (fun X => (Nat.card (MarkedSpace G X) : ℝ) / total p hG X) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (nonsurjective_negligible p hp hG)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [total_pos p hp hG] with X hx
  rw [prob,all_card p hp hG]
  apply sub_eq_iff_eq_add.mpr
  change 1 = (_ : ℝ) / total p hG X + _ / total p hG X
  rw [← add_div,total_split p hp hG,div_self hx.ne']

include hp hG in
theorem transfer_bounded [Nontrivial G]
    [∀ X, Fintype (Characters G X)] [∀ X, Fintype ↥(MarkedSpace G X)]
    (u : ∀ X, Characters G X → ℂ) (v : ∀ X, ↥(MarkedSpace G X) → ℂ)
    (hv : ∀ X φ, v X φ = u X (removeMark p hp hG φ))
    {C : ℝ} (hC : 0 ≤ C) (hu : ∀ X a, ‖u X a‖ ≤ C) :
    Tendsto (fun X => (𝔼 a, u X a) - (𝔼 b, v X b)) atTop (𝓝 0) :=
  tendsto_expect_sub_equiv (fun X (f : Characters G X) => onto f)
    (nonsurjective_negligible p hp hG) (markedEquiv p hp hG) u v hv hC hu

end ECPoints.Conductor.HaarFinite.Tame

#print axioms ECPoints.Conductor.HaarFinite.Tame.marked_density
#print axioms ECPoints.Conductor.HaarFinite.Tame.transfer_bounded
