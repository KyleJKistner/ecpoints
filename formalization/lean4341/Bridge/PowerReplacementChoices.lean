import Bridge.PowerReplacementGenerator
import Bridge.ProcyclicSamplingEffective

/-!
# The exact finite set of inertial directions and effective labels

For inertia order p^(n+1) and a target of order p^(d+1), there are
φ(p^(n+1)) possible directions and p^(n+1) effective labels.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 120000
open OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix Selmer Filter
open scoped MatrixGroups Matrix Classical Topology
namespace ECPoints.PowerLocal.Replacement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Global.NorthBridge
open MarkedData Module

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (d : ℕ)
local notation "M" => p.val ^ (d+1)
local notation "C" => Multiplicative (ZMod (M))
local notation "k" => ZMod p
variable (n : ℕ)

namespace Choice

abbrev Direction := {t : (C) // orderOf t = p.val ^ (n+1)}
abbrev Label := {z : (C) // Sampling.Effective p (d+1) (n+1) z}
abbrev Both := Direction p d n × Label p d n

theorem direction_card (le : n ≤ d) :
    Fintype.card (Direction p d n) = p.val^n * (p.val-1) := by
  have card : Fintype.card (C) = p.val^(d+1) :=
    Nat.card_eq_fintype_card.symm.trans (Sampling.cyclic_card p (d+1))
  have dv : p.val^(n+1) ∣ Fintype.card (C) := by
    rw [card]
    exact pow_dvd_pow p.val (Nat.succ_le_succ le)
  unfold Direction
  rw [Fintype.card_subtype,IsCyclic.card_orderOf_eq_totient dv,
    Nat.totient_prime_pow_succ p.property]

theorem label_card (le : n ≤ d) :
    Fintype.card (Label p d n) = p.val^(n+1) :=
  Nat.card_eq_fintype_card.symm.trans (Sampling.effective_card p _ _ (Nat.succ_le_succ le))

theorem card (le : n ≤ d) :
    Fintype.card (Both p d n) = p.val^n * (p.val-1) * p.val^(n+1) := by
  unfold Both
  rw [Fintype.card_prod,direction_card p d n le,label_card p d n le]

theorem positive (le : n ≤ d) : 0 < Fintype.card (Both p d n) := by
  rw [card p d n le]
  exact Nat.mul_pos (Nat.mul_pos (pow_pos p.property.pos _) (Nat.sub_pos_of_lt p.property.one_lt))
    (pow_pos p.property.pos _)

theorem nontrivial (a : Direction p d n) : a.val ≠ 1 := by
  intro e
  have h := a.property
  rw [e,orderOf_one] at h
  exact (one_lt_pow₀ p.property.one_lt (Nat.succ_ne_zero n)).ne h

theorem effective (le : n ≤ d) (a : Both p d n) : a.2.val ^ orderOf a.1.val = 1 := by
  rw [a.1.property]
  exact (power_value p d (Nat.succ_le_succ le) a.2.val).mpr a.2.property

variable (D : Orientation) (q : Nat.Primes) (le : n ≤ d) (good : ¬bad E p q)
  (wide : width E p q = 2) (div : p.val^(n+1) ∣ q.val-1)

def entry (D : Orientation) (q : Nat.Primes) (le : n ≤ d) (good : ¬bad E p q)
    (wide : width E p q = 2) (div : p.val^(n+1) ∣ q.val-1) (a : Both p d n) : Entry E p d :=
  D.entry E p d q a.1.val a.2.val (by rw [a.1.property]; exact div)
    (nontrivial p d n a.1) (effective p d n le a) good wide

theorem entry_injective :
    Function.Injective (entry E p d n D q le good wide div) := by
  intro a b eq
  have f := congrArg Entry.factor eq
  have z := congrArg Entry.label eq
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext z)
  exact D.unique q a.1.val (a.1.property.symm ▸ div) b.1.val (b.1.property.symm ▸ div) f

end Choice
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.Choice.card
#print axioms ECPoints.PowerLocal.Replacement.Choice.entry_injective
