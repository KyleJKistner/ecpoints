import MRField.Collision
import MRField.ConditionedStock

/-!
# Distinctness of independent prime alternatives

A place admits at most n letters outside the fixed support. The
collision estimate concerns the underlying places, even if the
sampled characters could differ.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Sampling
open Primes Ray Auxiliary Sites Euler Primes.Cells
open scoped Topology
variable {k : Type} [Field k] [NumberField k]
  {L : IntermediateField ℚ ℂ} [NumberField L] {h : Arch.number k ≤ L}
  {p m n : ℕ} [hp : Fact p.Prime] [NeZero n] {s : Setup h n}
  {A : Type} {c : Atom (Arch.number k) n → A}
  {H a b U ε : ℝ} {x B i j J : ℕ} {E : Character k → Prop}


namespace Uniform
open Finset Function
variable {Ω : Type} [Fintype Ω] {K : Type} [Field K] [NumberField K]

theorem over_place (f : Ω → Atom K n) (hf : Injective f)
    (ht : ∀ w, ¬ (f w).1.resPrime.val ∣ n) (v : FinPlace K) :
    (Nat.card {w : Ω // (f w).1 = v} : ℝ) ≤ n := by
  by_cases h : ∃ w, (f w).1 = v
  · obtain ⟨w,rfl⟩ := h
    have hx (a : Atom K n) (v : FinPlace K) (e : a.1 = v) :
        ∃ y : Letter n v, (⟨v,y⟩ : Atom K n) = a := by
      subst v
      exact ⟨a.2,rfl⟩
    choose g he using fun u : {u : Ω // (f u).1 = (f w).1} => hx (f u.val) _ u.prop
    have hg : Injective g := by
      intro a b hab
      apply Subtype.ext
      apply hf
      rw [← he a,← he b,hab]
    have hc := Nat.card_le_card_of_injective _ hg
    rw [Nat.card_eq_fintype_card (α := Letter n _)] at hc
    exact (Nat.cast_le.mpr hc).trans ((letters _).symm.trans_le (w_le (NeZero.ne n) _ (ht w)))
  have : IsEmpty {w : Ω // (f w).1 = v} := ⟨fun w => h ⟨w.val,w.prop⟩⟩
  simp

theorem collision (M : Type) [Fintype M] [DecidableEq M]
    (f : Ω → Atom K n) (hf : Injective f)
    (ht : ∀ w, ¬ (f w).1.resPrime.val ∣ n) {u : ℝ} (hu : 0 < u)
    (hc : u ≤ (Nat.card Ω : ℝ)) :
    prob (fun z : M → Ω => ¬ Injective (fun a => (f (z a)).1)) ≤
      (Fintype.card M : ℝ)^2 * (n / u) := by
  rw [Nat.card_eq_fintype_card] at hc
  have : Nonempty Ω := Fintype.card_pos_iff.mp (Nat.cast_pos.mp (hu.trans_le hc))
  refine clash M (fun w => (f w).1) (by positivity) fun v => ?_
  rw [uniform]
  exact div_le_div₀ (Nat.cast_nonneg _) (over_place f hf ht v) hu hc

end Uniform
end Sampling
end MRField
#print axioms MRField.Sampling.Uniform.collision
