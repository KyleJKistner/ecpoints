import Bridge.PrimeDigit

/-!
# A compatible system of normalizing local cycles

The system starts at precision one at a single fixed prime. At every
subsequent precision it agrees on all cochain values after reduction.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4800
namespace ECPoints.Global.Prime
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open Arithmetic (Bottom supQ)
open Procyclic Selmer Selmer.Primitive ScalarRealization ArithDual
open Function Filter Topology
attribute [local instance] factInterp

variable {s : Set Nat.Primes} {p : Nat.Primes} {r : ℕ} (hp : p ∈ s)
  (e : Embeddings) (θ : ZMod (p.val ^ r) →+* ZMod p)

variable (M : Marks s)

local notation "A₀" => sites e M
local notation "H₀" => globalConditions hp
local notation "L₀" => localConditions e hp
local notation "W" => powerCharacter hp r
local notation "X" => character hp


variable (odd : 2 < p.val) (v : s)

abbrev SiteCycles (r : ℕ) := MixedTrace.cycles ((powerCharacter hp r).comp ((A₀).loc v)) (𝓝)

def generator : ∀ n : ℕ, SiteCycles hp e M v (n+1) :=
  Nat.rec (motive := fun n => SiteCycles hp e M v (n+1))
    (has_normalizer hp e (residue p 1 (by decide)) M (by decide) v
      (invariant e hp odd v) (invariant_injective e hp odd v)).choose
    (fun _ prev => (lift_local hp e M v prev).choose)

theorem generator_step (n : ℕ) (g h : (A₀).D v) :
    digit p (n+1) ((generator hp e M odd v (n+1)).val g h) =
      (generator hp e M odd v n).val g h := by
  exact (lift_local hp e M v (generator hp e M odd v n)).choose_spec g h

def reducedGenerator (n : ℕ) :=
  (⟨_,MixedTrace.reduce_cycle (A := (A₀)) (O := fun _ => 𝓝) (residue p (n+1) (Nat.succ_pos _))
    (reduce_power hp _ (Nat.succ_pos _)) v (generator hp e M odd v n)⟩ :
    ScalarRealization.cycles ((X).comp ((A₀).loc v)) (𝓝))

theorem generator_reduction (n : ℕ) :
    reducedGenerator hp e M odd v n = reducedGenerator hp e M odd v 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine Eq.trans ?_ ih
    apply Subtype.ext
    funext g h
    exact (digit_residue (Nat.succ_pos n) _).symm.trans
      (congrArg (residue p (n+1) (Nat.succ_pos _)) (generator_step hp e M odd v n g h))

theorem generator_one (n : ℕ) :
    invariant e hp odd v (((L₀) v).cls (reducedGenerator hp e M odd v n)) = 1 := by
  rw [generator_reduction]
  exact (has_normalizer hp e (residue p 1 (by decide)) M (by decide) v
    (invariant e hp odd v) (invariant_injective e hp odd v)).choose_spec

end ECPoints.Global.Prime

#print axioms ECPoints.Global.Prime.generator_step
#print axioms ECPoints.Global.Prime.generator_one
