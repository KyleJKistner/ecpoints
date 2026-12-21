import Bridge.TupleColumnForm

/-!
# Generating additive characters on the finite cyclotomic quotient

A character that is nonzero on the conjugate of the final power of π
identifies its translates with the entire geometric character group.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 4000
namespace ECPoints.PadicChart
open Filter Topology

set_option synthInstance.maxHeartbeats 180000
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open Selmer Selmer.SwitchRing.Frame Arithmetic KummerPreimage Primitive
open Selmer.ResidualRows Selmer.Bar Selmer.ContinuousFibre Selmer.FibreSubgroup
open ECPoints.Curve ECPoints.Local.Unramified
open scoped Fin.NatCast ECPoints.Tate

open OAI.NumberTheory.Transcendence Modularity Arith Arith.LocalCoh
open ArithDual ArithDual.Audit
open scoped Fin.CommRing

open Module
namespace TupleLevel
namespace Coeff

section General
variable {R : Type*} [CommRing R]

theorem dichotomy (π : R) (h : ∀ x, IsUnit x ∨ π ∣ x) (n : ℕ) (x : R) :
    x ∣ π^n ∨ π^(n+1) ∣ x := by
  induction n generalizing x with
  | zero =>
    rw [pow_one,pow_zero]
    exact (h x).imp (fun hx => hx.dvd) id
  | succ n ih =>
    rcases h x with hx | ⟨y,rfl⟩
    · exact Or.inl hx.dvd
    rw [pow_succ' π (n+1),pow_succ' π n]
    exact (ih y).imp (mul_dvd_mul_left π)
      (by intro h'; simpa only [pow_succ' π n] using mul_dvd_mul_left π h')

variable {D : Type*} [AddCommGroup D]

def translate (f : R →+ D) : R →+ R →+ D :=
  AddMonoidHom.mk' (fun s => AddMonoidHom.mk' (fun t => f (t*s))
    (fun t u => by rw [add_mul,map_add]))
    (fun s r => AddMonoidHom.ext fun t => by
      change f (t*(s+r)) = f (t*s) + f (t*r)
      rw [mul_add,map_add])

lemma translate_apply (f : R →+ D) (s t : R) : translate f s t = f (t*s) := rfl

end General

variable {O : Type} [CommRing O] [StarRing O] {p : Nat.Primes}
  (C : Cyclo.Data O (ZMod p.val) p.val) (m : ℕ)
local notation "S" => C.R (m+1)
local notation "r" => C.fJ (m+1) C.π

theorem dvd_socle (s : S) (hs : s ≠ 0) : s ∣ r^m := by
  have h (a : S) : IsUnit a ∨ r ∣ a := by
    by_cases ha : C.residue (Nat.succ_pos m) a = 0
    · exact Or.inr ((C.residue_kernel _ a).mp ha)
    exact Or.inl ((C.unit_iff _ a).mpr ha)
  refine (dichotomy r h m s).resolve_right (fun hd => hs ?_)
  rw [(C.pow_zero_iff _ _).mpr (le_refl _),zero_dvd_iff] at hd
  exact hd

theorem dvd_socle_star (s : S) (hs : s ≠ 0) : s ∣ star (r^m) := by
  have h : star s ≠ 0 := by
    intro h
    exact hs (by rw [← star_star s,h,star_zero])
  obtain ⟨z,hz⟩ := dvd_socle C m (star s) h
  exact ⟨star z,by rw [hz,star_mul,star_star,mul_comm]⟩

theorem translate_bijective {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (f : S →+ Additive Kˣ) (hf : f (star (r^m)) ≠ 0) : Function.Bijective (translate f) := by
  apply perfect_of_separates
  intro s h
  by_contra hs
  obtain ⟨z,hz⟩ := dvd_socle_star C m s hs
  apply hf
  rw [hz,mul_comm]
  exact h z

end Coeff
end TupleLevel
end ECPoints.PadicChart

#print axioms ECPoints.PadicChart.TupleLevel.Coeff.translate_bijective
