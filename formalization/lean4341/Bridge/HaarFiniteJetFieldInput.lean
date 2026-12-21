import Bridge.HaarFiniteJetAux
import Bridge.HaarFiniteJetSigns
import Bridge.NorthPrefixCharacter

/-!
# Reducing switch exponents only in the old scalar action

The old variables take values in characteristic p. Their prefix on
the original group agrees exactly with the one formed using reduced
exponents. This reduction leaves the higher-power diagram and all
its local conditions untouched.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8000
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite

open OAI.NumberTheory.Transcendence Arith
open ECPoints.Global.Arithmetic (supQ)
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Statement ECPoints.Curve
open ECPoints.Global ECPoints.Global.NorthBridge
open Selmer Selmer.SwitchRing Selmer.SwitchRing.Frame.Arithmetic
open scoped Classical Fin.CommRing ECPoints.Tate Topology

variable {p : Nat.Primes} {k : ℕ} {I : Type}

def fieldReduction (p : Nat.Primes) (k : ℕ) :
    Fin (p.val ^ (k + 1)) →+* Fin p.val :=
  (ZMod.finEquiv p.val).symm.toRingHom.comp (residueAt p k)

theorem fieldReduction_val (p : Nat.Primes) (k : ℕ) (a : Fin (p.val ^ (k + 1))) :
    ((fieldReduction p k a).val : ZMod p.val) = (a.val : ZMod p.val) := by
  rw [← map_natCast (ZMod.finEquiv p.val), Fin.cast_val_eq_self]
  exact ((ZMod.finEquiv p.val).apply_symm_apply (residueAt p k a)).trans
    (residueAt_val p k a)

theorem fieldPrefix_eq {C Γ : Type} [CommRing C] [Group Γ] [Fintype I]
    (ι : ZMod p.val →+* C)
    (t : I → C) (sq : ∀ i, t i ^ 2 = 0)
    (ch : (p.val : C) = 0) (ord : ((p.val ^ (k + 1) : ℕ) : C) = 0)
    (ψ : I → Additive Γ →+ Fin (p.val ^ (k + 1))) (g : Γ) :
    «prefix» t sq ch (ν (fun i => (fieldReduction p k).toAddMonoidHom.comp (ψ i)) g) =
      «prefix» t sq ord (ν ψ g) := by
  rw [prefix_apply, prefix_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h := congrArg ι (fieldReduction_val p k (-ψ i (.ofMul g)))
  rw [map_neg, map_natCast, map_natCast] at h
  change 1 + (-fieldReduction p k (ψ i (.ofMul g))).val • t i =
    1 + (-ψ i (.ofMul g)).val • t i
  rw [nsmul_eq_mul, nsmul_eq_mul, h]

namespace SwitchSource

variable {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {χ : ProfileChar p k} {δ : I → ProfileChar p k}
    (S : SwitchSource E χ δ) (aux : S.Auxiliary)

def fieldInput : SwitchInput E p I where
  s := S.sites
  fs := S.finite
  hp := S.prime
  good := S.good
  M := S.marks
  quiet := S.quiet
  h0 := S.silent
  h1 := aux.quiet _ (Or.inr rfl)
  p_out h := (show Quiet E p p from h).away rfl
  hquiet _ h := h
  χ := (fieldReduction p k).toAddMonoidHom.comp S.baseline
  ψ i := (fieldReduction p k).toAddMonoidHom.comp (S.changeBy i)
  lc g := (S.lc g).mono fun _ he => congrArg (fieldReduction p k) he
  lcψ i g := (S.cont i g).mono fun _ he => congrArg (fieldReduction p k) he
  fixed v hv g := by
    apply (unchanged _ _).mpr
    intro i
    exact (congrArg (fieldReduction p k) ((unchanged _ _).mp (S.fixed v hv g) i)).trans
      (map_zero _)

end SwitchSource
end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.fieldPrefix_eq
#print axioms ECPoints.Conductor.HaarFinite.SwitchSource.fieldInput
