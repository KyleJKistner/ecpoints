import Bridge.HaarFiniteJetInertia

/-!
# Signed residue observations of cyclic characters

The arithmetic frame reads inverse character exponents. Passing to the
residue field preserves that sign. A single inertia value of one on
each selected factor is sufficient for the old ring action.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6800
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite

open Selmer
open scoped Classical Fin.CommRing

variable {p : Nat.Primes} {k : ℕ} {T I G Λ V : Type*} [Group G] [Group Λ]

local instance (p : Nat.Primes) : Fact (Nat.Prime p.val) := ⟨p.2⟩
local instance (p : Nat.Primes) : NeZero p.val := ⟨p.2.ne_zero⟩

def residueAt (p : Nat.Primes) (k : ℕ) :
    Fin (p.val ^ (k + 1)) →+* ZMod p.val :=
  (ZMod.castHom (dvd_pow_self p.val (Nat.succ_ne_zero k)) (ZMod p.val)).comp
    (ZMod.finEquiv (p.val ^ (k + 1))).toRingHom

theorem residueAt_val (p : Nat.Primes) (k : ℕ) (a : Fin (p.val ^ (k + 1))) :
    residueAt p k a = (a.val : ZMod p.val) := by
  exact (congrArg (residueAt p k) (Fin.cast_val_eq_self a).symm).trans (map_natCast (residueAt p k) a.val)

variable (θ : T → Additive Λ →+ Fin (p.val ^ (k + 1)))

def signedValues : Λ →* Multiplicative (T → ZMod p.val) where
  toFun g := Multiplicative.ofAdd fun i => -residueAt p k (θ i (.ofMul g))
  map_one' := by
    apply Multiplicative.toAdd.injective
    funext i
    change -residueAt p k (θ i 0) = 0
    rw [map_zero, map_zero, neg_zero]
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    funext i
    change -residueAt p k (θ i (.ofMul a + .ofMul b)) =
      -residueAt p k (θ i (.ofMul a)) + -residueAt p k (θ i (.ofMul b))
    rw [map_add, map_add, neg_add]

theorem signedValues_read (ψ : I → Additive G →+ Fin (p.val ^ (k + 1)))
    (u : T → I) (s : G →* Λ)
    (he : ∀ g i, θ i (.ofMul (s g)) = ψ (u i) (.ofMul g))
    (g : G) (i : T) :
    (signedValues θ (s g)).toAdd i =
      ((SwitchRing.Frame.Arithmetic.ν ψ g).toAdd (u i)).val := by
  change -residueAt p k (θ i (.ofMul (s g))) = ((-ψ (u i) (.ofMul g)).val : ZMod p.val)
  rw [he, ← map_neg, residueAt_val]

theorem signedValues_isolated [AddCommGroup V] [Module (ZMod p.val) V]
    (L : Λ →* Module.End (ZMod p.val) V)
    (h : ∀ i, ∃ g, L g = 1 ∧ θ i (.ofMul g) = 1 ∧
      ∀ j, j ≠ i → θ j (.ofMul g) = 0) :
    IsolatedValues (k := ZMod p.val) L (signedValues θ) := by
  intro i
  obtain ⟨g, hg, hi, hj⟩ := h i
  refine ⟨g, hg, ?_, ?_⟩
  · change -residueAt p k (θ i (.ofMul g)) ≠ 0
    rw [hi, map_one]
    exact neg_ne_zero.mpr one_ne_zero
  · intro j ne
    change -residueAt p k (θ j (.ofMul g)) = 0
    rw [hj j ne, map_zero, neg_zero]

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.signedValues_read
#print axioms ECPoints.Conductor.HaarFinite.signedValues_isolated
