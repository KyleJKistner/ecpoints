import Bridge.HaarFiniteJetChoose
import Bridge.HaarFiniteJetOldWitness
import Bridge.HaarFiniteJetTargets

/-!
# Actual prefix diagrams for the selected positions of an array

Only the positions chosen for this one target must have clean and
pairwise disjoint prime pairs. Other arrays on the same switch source
are allowed to overlap this one.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8700
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite

open OAI.NumberTheory.Transcendence Arith
open ECPoints.Global.Arithmetic (supQ)
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Statement ECPoints.Curve
open ECPoints.Global ECPoints.Global.RelativeVariety Residues ECPoints.Global.NorthBridge
open Selmer Selmer.Primitive ECPoints.PrimePowerSwitch
open scoped Classical Fin.CommRing ECPoints.Tate Topology

variable {p : Nat.Primes} {k : ℕ} {I T : Type}
    {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {χ : ProfileChar p k} {δ : I → ProfileChar p k}


variable {Q : Type} {place : Q ↪ I}

structure PairSchedule (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (δ : I → ProfileChar p k) (place : Q ↪ I) where
  left : I → Nat.Primes
  right : I → Nat.Primes
  clean : ∀ q, PrimitivePair E (δ (place q)) (left (place q)) (right (place q))
  apart : ∀ q z, q ≠ z →
    (left (place q) ≠ left (place z) ∧ left (place q) ≠ right (place z)) ∧
    (right (place q) ≠ left (place z) ∧ right (place q) ≠ right (place z))

namespace PairSchedule
variable [Fintype Q] (C : PairSchedule E δ place) (r : Q → ℕ) (q : Q)
    (S : SwitchSource E χ δ) (aux : S.Auxiliary)

def previous (place : Q ↪ I) (r : Q → ℕ) (q : Q) : ↥(earlier r q) → I :=
  fun z => place z.val

theorem separate (i j : ↥(earlier r q)) (h : j ≠ i) :
    C.right (previous place r q i) ≠ C.left (previous place r q j) ∧
    C.right (previous place r q i) ≠ C.right (previous place r q j) :=
  (C.apart i.val j.val (fun he => h (Subtype.ext he.symm))).2

theorem fresh₀ : C.left (place q) ∉ earlierPrimes (previous place r q) C.left C.right := by
  intro h
  obtain ⟨i, he⟩ := (earlierPrimes_mem _ _ _ _).mp h
  have hn : q ≠ i.val := fun hz => earlier_fresh r q
    (Eq.mp (congrArg (fun z => z ∈ earlier r q) hz.symm) i.property)
  exact he.elim (C.apart q i.val hn).1.1 (C.apart q i.val hn).1.2

theorem fresh₁ : C.right (place q) ∉ earlierPrimes (previous place r q) C.left C.right := by
  intro h
  obtain ⟨i, he⟩ := (earlierPrimes_mem _ _ _ _).mp h
  have hn : q ≠ i.val := fun hz => earlier_fresh r q
    (Eq.mp (congrArg (fun z => z ∈ earlier r q) hz.symm) i.property)
  exact he.elim (C.apart q i.val hn).2.1 (C.apart q i.val hn).2.2

def retained : RetainedSites S :=
  pairedSites S (previous place r q) C.left C.right aux (fun i => C.clean i.val)

def step : (C.retained r q S aux).Pair :=
  pairedStep S (previous place r q) C.left C.right aux (fun i => C.clean i.val)
    (place q) (C.clean q) (C.fresh₀ r q) (C.fresh₁ r q)

theorem marking : Nonempty ((C.step r q S aux).Marking (place q)) :=
  (C.step r q S aux).marking_exists _ (C.clean q)

theorem observation :
    ∃ obs : GKS (supQ (C.retained r q S aux).support) →*
        Multiplicative (↥(earlier r q) → ZMod p.val),
      (∀ g i, (obs (Prime.project (C.retained r q S aux).keep g)).toAdd i =
        ((SwitchRing.Frame.Arithmetic.ν S.changeBy g).toAdd (place i.val)).val) ∧
      IsolatedValues (C.retained r q S aux).oldAction obs :=
  paired_observation S (previous place r q) C.left C.right aux (fun i => C.clean i.val)
    (C.separate r q)

end PairSchedule
end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.marking
#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.observation
