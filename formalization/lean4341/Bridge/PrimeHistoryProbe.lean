import Bridge.PrimeHistoryKummer

/-!
# A fixed inertia element at each potential old prime

An inertially fixed root of a uniformizer would have integral valuation.
This gives a normalized probe depending only on p and q.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 570000
set_option maxRecDepth 5500
namespace ECPoints.Global.Prime.Excision.History
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ)
open Filter Topology
open scoped Classical
attribute [local instance] factInterp
variable {s t : Set Nat.Primes} {p : Nat.Primes}

open Selmer.Bar Selmer.Frobenius
open ECPoints.Global.NorthBridge
open ECPoints.Global.Prime.Excision.Marked Marked.FieldModel

open Brauer

theorem nonzero (p q : Nat.Primes) :
    ∃ a : GQp q, a ∈ North.inertia q ∧ -kummer point p q a ≠ 0 := by
  by_contra! e
  let u := uniformRoot point p q
  have inert (a : GQp q) (ha : a ∈ North.inertia q) : action q a u = u := by
    apply div_eq_one.mp
    have h := uniformRoot_ratio point p q a
    rw [e a ha,μ,mul_zero,AddChar.map_zero_eq_one] at h
    exact h.symm
  have norm := ord_norm inert
  have h : ‖u.val‖ ^ p.val = ‖(q.val : Qpbar q)‖ :=
    by rw [← norm_pow,← Units.val_pow_eq_pow_val]; exact congrArg _ (uniformRoot_power point p q)
  have eq : ord q u * (p.val : ℤ) = 1 := by
    apply zpow_right_injective₀ (North.norm_p_pos q) (North.norm_p_lt_one q).ne
    dsimp only
    erw [zpow_mul,zpow_natCast,zpow_one,← norm]
    exact h
  have hdiv : (p.val : ℤ) ∣ 1 := ⟨ord q u,eq.symm.trans (mul_comm _ _)⟩
  exact p.property.not_dvd_one (by exact_mod_cast hdiv)

variable {q : Nat.Primes}
theorem exists_probe (hpq : p.val ∣ q.val - 1) :
    ∃ a : GQp q, a ∈ North.inertia q ∧ -kummer point p q a = 1 := by
  obtain ⟨a,ha,ne⟩ := nonzero p q
  let k := fun x => -kummer point p q x
  have add (x y : GQp q) : k (x*y) = k x + k y := by
    let hp : p ∈ (Set.univ : Set Nat.Primes) := Set.mem_univ _
    unfold k
    rw [kummer_mul point hp,trivial_at hpq point hp,one_mul,neg_add,add_comm]
  have pow (n : ℕ) : k (a^n) = n * k a := by
    induction n with
    | zero =>
      have h := add 1 1
      rw [one_mul] at h
      rw [pow_zero,Nat.cast_zero,zero_mul]
      exact add_left_cancel (h.symm.trans (add_zero _).symm)
    | succ n ih => rw [pow_succ,add,ih,Nat.cast_succ,add_mul,one_mul]
  let n := ((k a)⁻¹).val
  refine ⟨a ^ n,(North.inertia q).pow_mem ha n,?_⟩
  change k (a^n) = 1
  rw [pow,ZMod.natCast_zmod_val,inv_mul_cancel₀ ne]

def probe (p q : Nat.Primes) : GQp q :=
  Classical.epsilon fun a : GQp q => a ∈ North.inertia q ∧ -kummer point p q a = 1

theorem probe_spec (hpq : p.val ∣ q.val - 1) :
    probe p q ∈ North.inertia q ∧ -kummer point p q (probe p q) = 1 :=
  Classical.epsilon_spec (exists_probe hpq)

end ECPoints.Global.Prime.Excision.History
#print axioms ECPoints.Global.Prime.Excision.History.probe_spec
