import Bridge.ConductorConditionalTV
import Bridge.ProcyclicSamplingConditional

/-! Real joint probabilities for the attained residual image and Kummer readings.
Independence is used only under triviality of the common extension. -/
noncomputable section
namespace ECPoints.Curve.Sampling
open Selmer Selmer.FibreSubgroup OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Curve.Record Record.Kummer
open scoped Classical
open ECPoints.Conductor

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (n k : ℕ) (hk : k ≤ n+1) (T : Finset Nat.Primes)
    (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (hc : common E p n k T = cut (level p n))
    (σ : Equiv.Perm (Reading p k T))

local notation "S₀" => LinearImage E p n
local notation "A₀" => Reading p k T
local notation "J₀" => Joint E p n k hk T

def quietMass : ℝ :=
  (Nat.card {u : S₀ // Quiet E p n u} : ℝ) / Nat.card S₀

def silentJointMass (v : A₀) : ℝ :=
  (Nat.card {x : J₀ // widthZero E p n k hk T x ∧ observe E p n k hk T σ x = v} : ℝ) /
    Nat.card J₀

include hp hi in
theorem quietMass_pos : 0 < quietMass E p n := by
  have h := quiet_pos E p n hp hi
  have hs : 0 < Nat.card S₀ := Nat.card_pos
  unfold quietMass
  positivity

include hp hi hc in
theorem silentJointMass_eq (v : A₀) :
    silentJointMass E p n k hk T σ v = quietMass E p n / Nat.card A₀ := by
  obtain ⟨e, _⟩ := label_equiv E p n k hk T hp hc σ
  rw [silentJointMass, (silent_vectors E p n k hk T hp hi hc σ).2.2 v,
    Nat.card_congr e, Nat.card_prod, Nat.cast_mul, quietMass, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
  ring

include hp hi hc in
theorem silentJointMass_sum :
    ∑ v : A₀, silentJointMass E p n k hk T σ v = quietMass E p n := by
  have hn : (Nat.card A₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  simp only [silentJointMass_eq E p n k hk T hp hi hc σ, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  exact mul_div_cancel₀ _ hn

include hp hi hc in
theorem silent_conditioned_box (R : T → Multiplicative (ZMod (p.val ^ k)) → Prop) :
    (conditioned E p n k hk T (widthZero E p n k hk T)
      (fun x => ∀ i, R i (observe E p n k hk T σ x i)) : ℝ) =
        ∏ i, (Nat.card {z // R i z} : ℝ) / (p.val : ℝ) ^ k := by
  let Q := fun v : A₀ => ∀ i, R i (v i)
  have he : Nat.card {v : A₀ // Q v} = ∏ i, Nat.card {z // R i z} := by
    let e : {v : A₀ // Q v} ≃ (∀ i : T, {z // R i z}) := Equiv.subtypePiEquivPi
    rw [Nat.card_congr e, Nat.card_pi]
  have h := silent_events E p n k hk T hp hc σ Q
  rw [he] at h
  have hn : 0 < Nat.card {x : J₀ // widthZero E p n k hk T x} := by
    rw [(silent_vectors E p n k hk T hp hi hc σ).2.1]
    exact Nat.mul_pos (quiet_pos E p n hp hi) (pow_pos (pow_pos p.property.pos _) _)
  have hp' := p.property.pos
  rw [conditioned, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_coe, div_eq_div_iff (by positivity)
      (by positivity), mul_comm (∏ i, (Nat.card {z // R i z} : ℝ))]
  exact_mod_cast h

end ECPoints.Curve.Sampling
#print axioms ECPoints.Curve.Sampling.silent_conditioned_box
#print axioms ECPoints.Curve.Sampling.silentJointMass_sum
