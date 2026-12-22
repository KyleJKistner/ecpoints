import Bridge.PowerReplacementRationalOrbit
import Mathlib.GroupTheory.Sylow

/-!
# A group whose order divides |SL₂(𝔽ₚ)|

Its Sylow p-subgroups have order at most p. Their number is at most
p+1, and every nonidentity element of exponent p lies in just one.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 150000
namespace ECPoints.Exclusion.PrimeIdeals
open Filter Module NumberField
open OAI.NumberTheory.RankCircuits hiding FinPlace
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open scoped Classical Topology
open Subgroup
open scoped Pointwise
variable (p : Nat.Primes) {G : Type*} [Group G]
variable [Finite G] (h : Nat.card G ∣ p.val * (p.val^2 - 1))

theorem not_dvd_adjacent : ¬ p.val ∣ p.val ^ 2 - 1 := by
  have h : p.val ∣ p.val^2 := dvd_pow_self _ (by decide)
  have h' : 1 ≤ p.val^2 := Nat.one_le_pow 2 _ p.property.pos
  intro e
  exact p.property.not_dvd_one (by simpa only [Nat.sub_sub_self h'] using Nat.dvd_sub h e)

include h

theorem sylow_size (P : Sylow p.val G) : Nat.card P ∣ p.val := by
  obtain ⟨k,hk : Nat.card P = _⟩ := IsPGroup.iff_card.mp P.isPGroup'
  have hd := (card_subgroup_dvd_card (P : Subgroup G)).trans h
  change Nat.card P ∣ _ at hd
  rw [hk] at hd ⊢
  have le : k ≤ 1 := by
    by_contra! hn
    have e := (pow_dvd_pow p.val hn).trans hd
    nth_rw 1 [sq] at e
    exact not_dvd_adjacent p ((Nat.dvd_of_mul_dvd_mul_left p.property.pos e))
  simpa only [pow_one] using pow_dvd_pow p.val le

theorem sylow_count : Nat.card (Sylow p.val G) ≤ p.val + 1 := by
  let n := Nat.card (Sylow p.val G)
  let P : Sylow p.val G := Classical.choice Sylow.nonempty
  have hc : n.Coprime p.val :=
    (p.property.coprime_iff_not_dvd.mpr (not_dvd_card_sylow p.val G)).symm
  have hn : n ∣ p.val ^ 2 - 1 := hc.dvd_of_dvd_mul_left
    (P.card_dvd_index.trans ((P : Subgroup G).index_dvd_card.trans h))
  obtain ⟨q,hq⟩ := hn
  have h2 := p.property.two_le
  have h1 : 1 ≤ p.val^2 := Nat.one_le_pow 2 _ p.property.pos
  have e : q + 1 ≡ 0 [MOD p.val] := calc
    _ ≡ n * q + 1 [MOD p.val] := by
      simpa only [one_mul] using ((card_sylow_modEq_one p.val G).symm.mul_right q).add_right 1
    _ = p.val^2 := by rw [←hq,Nat.sub_add_cancel h1]
    _ ≡ 0 [MOD p.val] := Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self _ (by decide))
  have hq' := Nat.le_of_dvd (Nat.succ_pos _) (Nat.modEq_zero_iff_dvd.mp e)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < p.val - 1 by omega)
  calc
    _ ≤ n * q := Nat.mul_le_mul_left n (by omega)
    _ = p.val ^ 2 - 1 := hq.symm
    _ = (p.val+1) * (p.val-1) := by rw [Nat.mul_sub,Nat.add_mul,pow_two]; omega

theorem sylow_pow (P : Sylow p.val G) {x : G} (hx : x ∈ P) : x ^ p.val = 1 := by
  have he := (orderOf_dvd_natCard (⟨x,hx⟩ : P)).trans (sylow_size p h P)
  exact congrArg (fun y : P => y.val) (orderOf_dvd_iff_pow_eq_one.mp he)

theorem sylow_generated (P : Sylow p.val G) {x : G} (hx : x ∈ P) (ne : x ≠ 1) :
    zpowers x = (P : Subgroup G) := by
  have e := orderOf_eq_prime (sylow_pow p h P hx) ne
  apply eq_of_le_of_card_ge (zpowers_le.mpr hx)
  rw [Nat.card_zpowers,e]
  exact Nat.le_of_dvd p.property.pos (sylow_size p h P)

omit h [Finite G] in
theorem in_sylow {x : G} (hx : x ^ p.val = 1) (ne : x ≠ 1) : ∃ P : Sylow p.val G, x ∈ P := by
  have e := orderOf_eq_prime hx ne
  have hp : IsPGroup p.val (zpowers x) :=
    IsPGroup.of_card ((Nat.card_zpowers x).trans (e.trans (pow_one _).symm))
  obtain ⟨P,hP⟩ := hp.exists_le_sylow
  exact ⟨P,hP (mem_zpowers _)⟩

end ECPoints.Exclusion.PrimeIdeals

#print axioms ECPoints.Exclusion.PrimeIdeals.not_dvd_adjacent
#print axioms ECPoints.Exclusion.PrimeIdeals.sylow_size
#print axioms ECPoints.Exclusion.PrimeIdeals.sylow_count
#print axioms ECPoints.Exclusion.PrimeIdeals.sylow_pow
#print axioms ECPoints.Exclusion.PrimeIdeals.sylow_generated
#print axioms ECPoints.Exclusion.PrimeIdeals.in_sylow
