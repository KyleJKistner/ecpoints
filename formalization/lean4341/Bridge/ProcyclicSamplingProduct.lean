import Bridge.ProcyclicSamplingGood
import Bridge.ProcyclicSamplingEffective

/-!
# Product probabilities under a silent-width cut

Each prime may have a different projected inertia order. A position
can request success, failure or no condition.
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
variable (p : Nat.Primes) (a : ℕ) (T : Finset Nat.Primes)

def Request (j : ℕ) (flag : Option Bool) (x : Cyclic p a) : Prop :=
  match flag with
  | none => True
  | some true => Effective p a j x
  | some false => ¬ Effective p a j x

def wins (j : ℕ) (flag : Option Bool) : ℕ :=
  match flag with
  | none => p.val ^ a
  | some true => p.val ^ j
  | some false => p.val ^ a - p.val ^ j

theorem request_card (j : ℕ) (hj : j ≤ a) (flag : Option Bool) :
    Nat.card {x : Cyclic p a // Request p a j flag x} = wins p a j flag := by
  rcases flag with _ | (_ | _)
  · let e : {x : Cyclic p a // Request p a j none x} ≃ Cyclic p a :=
      ⟨Subtype.val,fun c => ⟨c,trivial⟩,fun _ => rfl,fun _ => rfl⟩
    exact (Nat.card_congr e).trans (cyclic_card p a)
  · change Nat.card {x : Cyclic p a // ¬ Effective p a j x} = p.val ^ a - p.val ^ j
    rw [← cyclic_card p a,← effective_card p a j hj,
      Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl (Effective p a j)]
  · exact effective_card p a j hj

def Profile (j : T → ℕ) (flag : T → Option Bool) (v : Reading p a T) : Prop :=
  ∀ i, Request p a (j i) (flag i) (v i)

theorem profile_card (j : T → ℕ) (hj : ∀ i, j i ≤ a) (flag : T → Option Bool) :
    Nat.card {v : Reading p a T // Profile p a T j flag v} =
      ∏ i, wins p a (j i) (flag i) := by
  let e : {v : Reading p a T // Profile p a T j flag v} ≃
      (∀ i : T, {x : Cyclic p a // Request p a (j i) (flag i) x}) :=
    Equiv.subtypePiEquivPi
  rw [Nat.card_congr e,Nat.card_pi]
  exact Finset.prod_congr rfl (fun i _ => request_card p a (j i) (hj i) _)

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (n : ℕ) (ha : a ≤ n+1)
    (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (hg : ∀ q ∈ T, q ≠ p ∧ Ramification.Good E q)
    (σ : Equiv.Perm (Reading p a T))
    (j : T → ℕ) (hj : ∀ i, j i ≤ a) (flag : T → Option Bool)

local notation "J₀" => Joint E p n a ha T

abbrev accepts (x : J₀) := Profile p a T j flag (observe E p n a ha T σ x)

include hp hg hj in
theorem good_profile_count :
    Nat.card {x : J₀ // widthZero E p n a ha T x ∧ accepts p a T E n ha σ j flag x} =
      Nat.card {u : LinearImage E p n // Quiet E p n u} * ∏ i, wins p a (j i) (flag i) := by
  have hc := common_good E p n a ha T hp hg
  rw [← profile_card p a T j hj flag]
  exact label_event E p n a ha T hp hc σ (Quiet E p n) (Profile p a T j flag)


def chance (r : ℕ) (f : Option Bool) : ℚ :=
  match f with
  | none => 1
  | some true => (p.val : ℚ) ^ r / (p.val : ℚ) ^ a
  | some false => 1 - (p.val : ℚ) ^ r / (p.val : ℚ) ^ a

theorem chance_eq (r : ℕ) (hr : r ≤ a) (f : Option Bool) :
    chance p a r f = (wins p a r f : ℚ) / (p.val : ℚ) ^ a := by
  have hn : (p.val : ℚ) ^ a ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr p.property.ne_zero)
  rcases f with _ | (_ | _)
  · simp only [chance,wins,Nat.cast_pow,div_self hn]
  · rw [chance,wins,Nat.cast_sub (Nat.pow_le_pow_right p.property.pos hr),
      Nat.cast_pow,Nat.cast_pow,sub_div,div_self hn]
  · simp only [chance,wins,Nat.cast_pow]

def silentChance (P : J₀ → Prop) : ℚ :=
  (Nat.card {x : J₀ // widthZero E p n a ha T x ∧ P x} : ℚ) /
    Nat.card {x : J₀ // widthZero E p n a ha T x}

include hp hi hj in
theorem profile_probability (hc : common E p n a T = cut (level p n)) :
    silentChance p a T E n ha (accepts p a T E n ha σ j flag) =
      ∏ i, chance p a (j i) (flag i) := by
  have ht := (silent_vectors E p n a ha T hp hi hc σ).2.1
  have h₀ : (Nat.card {u : LinearImage E p n // Quiet E p n u} : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (quiet_pos E p n hp hi).ne'
  have h₁ : Nat.card {x : J₀ // widthZero E p n a ha T x ∧ accepts p a T E n ha σ j flag x} =
      Nat.card {u : LinearImage E p n // Quiet E p n u} * ∏ i, wins p a (j i) (flag i) := by
    rw [← profile_card p a T j hj flag]
    exact label_event E p n a ha T hp hc σ (Quiet E p n) (Profile p a T j flag)
  have he := Finset.prod_congr (s₁ := Finset.univ) rfl (fun i _ => chance_eq p a (j i) (hj i) (flag i))
  rw [silentChance,h₁,ht,he,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_coe,Nat.cast_mul,Nat.cast_mul,mul_div_mul_left _ _ h₀]
  push_cast
  rfl

include hp hi hj hg in
theorem good_profile_probability :
    silentChance p a T E n ha (accepts p a T E n ha σ j flag) =
      ∏ i, chance p a (j i) (flag i) :=
  profile_probability p a T E n ha hp hi σ j hj flag (common_good E p n a ha T hp hg)

end ECPoints.Curve.Sampling

#print axioms ECPoints.Curve.Sampling.request_card
#print axioms ECPoints.Curve.Sampling.profile_card
#print axioms ECPoints.Curve.Sampling.good_profile_count
#print axioms ECPoints.Curve.Sampling.chance_eq
#print axioms ECPoints.Curve.Sampling.profile_probability
#print axioms ECPoints.Curve.Sampling.good_profile_probability
