import Bridge.HaarFiniteJetFrobenius
import Bridge.HaarFiniteJetSwitchAny

/-!
# The concrete test supplied to the archived comparison

The finite switch characters determine the inverse convention. All
nilpotence and high-degree conditions follow from the actual prefix
ring. The resulting test is definitionally the required jet readout.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 6900
set_option maxErrors 6

namespace ECPoints.Conductor.HaarFinite

open Selmer Selmer.SwitchRing
open scoped Classical Fin.CommRing

variable {p : Nat.Primes} {k j l d : ℕ} {Γ I : Type} [Group Γ]
  (ψ : I → Additive Γ →+ Fin (p.val ^ (k + 1)))
  (place : Fin j × Fin l ↪ I) (order : Fin j × Fin l → ℕ)
  (q : Fin j × Fin l) (V : ResidualMatrix p d)

def arrayTest :
    JetTest (ZMod p.val) (PrefixRing p j l) (Fin d) (Frame.Arithmetic.ν ψ) where
  t := jetSlot p place (earlier order q) q
  sq := jetSlot_sq place (earlier order q) q
  order := jetSlot_order p k j l
  h := place q
  eps := jetSlot_eps place (earlier order q) q
  other := jetSlot_other place (earlier order q) q
  η := fun g => ψ (place q) (.ofMul g)
  inverse := jet_inverse ψ (place q)
  units := prefix_reduction_units
  degree := j - 1
  Z := jetTarget (earlier order q) q V
  nil τ := by
    rw [prefix_reduction_unique τ]
    exact prefix_nilpotent p j l
  high τ := by
    rw [prefix_reduction_unique τ]
    exact jetTarget_high (earlier order q) q (earlier_fresh order q) V

theorem arrayTest_target :
    (arrayTest ψ place order q V).Z =
      if oldColumn q ⊆ earlier order q then
        oldProduct p q • V.map (algebraMap (ZMod p.val) (PrefixRing p j l)) else 0 :=
  jetTarget_eq _ _ (earlier_fresh order q) V

variable {R : Type} [CommRing R] [Fintype I] [DecidableEq I]
  (ρ : R →+* ZMod p.val)
  (A : Matrix (Fin d) (Fin d) (GroupRing R (Selmer.SwitchRing.Switches I (p.val ^ (k + 1)))))

/-- Each premise is the conclusion of `JetTest.of_realization` for the
specified test on the same fixed realization. -/
theorem jetPattern_of_arrayTest
    (h : ∀ a, (arrayTest ψ place order a V).Holds ρ A) :
    JetPattern ρ A place order V := h

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.arrayTest
#print axioms ECPoints.Conductor.HaarFinite.arrayTest_target
#print axioms ECPoints.Conductor.HaarFinite.jetPattern_of_arrayTest
