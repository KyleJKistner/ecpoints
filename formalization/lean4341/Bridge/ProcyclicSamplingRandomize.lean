import Bridge.ProcyclicSamplingSilent

/-!
# Randomization at a full-order silent position

This is the exact finite group count underlying the arithmetic
randomization step. No condition excludes p from the label set.
For p = 3 a nontrivial common field is not included in the uniform law.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5600

namespace ECPoints.Curve.Sampling
open Selmer Selmer.FibreSubgroup OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Curve.Record
open scoped Topology Classical


open Record.Kummer
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (n k : ℕ) (hk : k ≤ n+1) (T : Finset Nat.Primes)
    (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (hc : common E p n k T = cut (level p n))
    (hd : ¬ p.val ∣ Nat.card (residual E p).asGroupHom.range)
    (σ : Equiv.Perm (Reading p k T))

local notation "S₀" => LinearImage E p n
local notation "A₀" => Reading p k T
local notation "J₀" => Joint E p n k hk T

def widthZero (x : J₀) : Prop := Quiet E p n (linear E p n k hk T x)

theorem widthZero_iff (g : BaseGal p n) :
    widthZero E p n k hk T ((pair E p n k T hk).rangeRestrict g) ↔ Silent E p g.val :=
  quiet_iff E p n g

include hp hi hc in
theorem silent_vectors :
    0 < Nat.card {u : S₀ // Quiet E p n u} ∧
    Nat.card {x : J₀ // widthZero E p n k hk T x} =
      Nat.card {u : S₀ // Quiet E p n u} * (p.val ^ k) ^ T.card ∧
    ∀ v : A₀, Nat.card {x : J₀ // widthZero E p n k hk T x ∧
      observe E p n k hk T σ x = v} = Nat.card {u : S₀ // Quiet E p n u} :=
  ⟨quiet_pos E p n hp hi,label_total E p n k hk T hp hc (Quiet E p n),
    label_single E p n k hk T hp hc σ (Quiet E p n)⟩

include hp hc in
theorem silent_events (Q : A₀ → Prop) :
    Nat.card {x : J₀ // widthZero E p n k hk T x ∧ Q (observe E p n k hk T σ x)} *
      (p.val ^ k) ^ T.card =
    Nat.card {x : J₀ // widthZero E p n k hk T x} * Nat.card {v : A₀ // Q v} := by
  unfold widthZero
  rw [label_event E p n k hk T hp hc σ (Quiet E p n) Q,
    label_total E p n k hk T hp hc (Quiet E p n),mul_right_comm]

include hp hi hd in
theorem silent_prime_to_p :
    0 < Nat.card (Delta E p) - 1 ∧
    Nat.card {x : J₀ // widthZero E p n k hk T x} =
      (Nat.card (Delta E p) - 1) * (p.val ^ k) ^ T.card ∧
    ∀ v : A₀, Nat.card {x : J₀ // widthZero E p n k hk T x ∧
      observe E p n k hk T σ x = v} = Nat.card (Delta E p) - 1 := by
  rw [← quiet_card E p n hp hi hd]
  exact silent_vectors E p n k hk T hp hi (common_of_prime_to_p E p n k hk T hp hd) σ

include hi in
theorem silent_five (h₅ : 5 ≤ p.val) (Q : A₀ → Prop) :
    0 < Nat.card {x : J₀ // widthZero E p n k hk T x} ∧
    Nat.card {x : J₀ // widthZero E p n k hk T x ∧ Q (observe E p n k hk T σ x)} *
      (p.val ^ k) ^ T.card =
    Nat.card {x : J₀ // widthZero E p n k hk T x} * Nat.card {v : A₀ // Q v} := by
  have ho : 3 ≤ p.val := by omega
  have ht := common_of_five E p n k hk T h₅ hi
  obtain ⟨h,he,_⟩ := silent_vectors E p n k hk T ho hi ht σ
  exact ⟨he.symm ▸ Nat.mul_pos h (pow_pos (pow_pos p.property.pos k) T.card),
    silent_events E p n k hk T ho ht σ Q⟩

end ECPoints.Curve.Sampling

#print axioms ECPoints.Curve.Sampling.widthZero_iff
#print axioms ECPoints.Curve.Sampling.silent_vectors
#print axioms ECPoints.Curve.Sampling.silent_events
#print axioms ECPoints.Curve.Sampling.silent_prime_to_p
#print axioms ECPoints.Curve.Sampling.silent_five
