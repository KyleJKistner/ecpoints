import Bridge.HaarFiniteJetFieldInput
import Bridge.HaarFiniteJetSchedule

/-!
# Support and descent of the earlier characters

This uses just the inertia supports of the selected pairs. In particular
the discarded positions need not have their own clean inertia patterns.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8700
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite.PairSchedule

open OAI.NumberTheory.Transcendence Arith
open ECPoints.Global.Arithmetic (supQ)
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Statement ECPoints.Curve
open ECPoints.Global ECPoints.Global.RelativeVariety Residues ECPoints.Global.NorthBridge
open Selmer Selmer.Primitive ECPoints.PrimePowerSwitch
open DualNumber TrivSqZeroExt
open scoped Classical Fin.CommRing ECPoints.Tate Topology

variable {p : Nat.Primes} {k : ℕ} {I Q : Type} [Fintype Q] {place : Q ↪ I}
    {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {χ : ProfileChar p k} {δ : I → ProfileChar p k}
    (C : PairSchedule E δ place) (r : Q → ℕ) (q : Q)
    (S : SwitchSource E χ δ) (aux : S.Auxiliary)

local notation "B" => C.retained r q S aux
local notation "T" => Set.range (previous place r q)
local notation "D" => S.fieldInput aux

theorem unramified (i : (T)) (v : Nat.Primes) (hv : v ∉ (B).support) :
    ¬IsRamifiedAt v (δ i.val) := by
  intro hr
  obtain ⟨z, he⟩ := i.property
  rw [← he] at hr
  exact hv ((B).contains ((earlierPrimes_mem (previous place r q) C.left C.right v).mpr
    ⟨z, ((C.clean z.val).ramified_iff v).mp hr⟩))

theorem supported {R : Type} [CommRing R]
    (u : I → R[ε]) (off : ∀ i, i ∉ (T) → (u i).fst = 0) :
    SwitchInput.Supported E p (D) u (B).support := by
  intro v hv g hg i hi
  have hm : i ∈ (T) := Classical.byContradiction (fun h => hi (off i h))
  have ho : δ i (North.loc v g) = 1 := Classical.byContradiction fun h =>
    C.unramified r q S aux ⟨i,hm⟩ v hv ⟨g,hg,h⟩
  have he := (Higher.factors_loc p k (decode p k (δ i)) (S.changeBy i) (S.actual i)
    v g).trans (decode_zero_of_one _ _ ho)
  exact (congrArg (fieldReduction p k) he).trans (map_zero _)

theorem earlier_fields :
    ∃ ψ : (T) → Additive (GKS (supQ (B).support)) →+ Fin p.val,
      (∀ i, LC₁ (𝓝) (fun g => ψ i (.ofMul g))) ∧
      ∀ i : (T), ∀ g : North.GQ,
        ψ i (.ofMul (π (B).support g)) = (D).ψ i.val (.ofMul (π S.sites g)) := by
  have rest (i : (T)) : Higher.Factors p k (decode p k (δ i.val)) (B).support := by
    apply factors_on (δ i.val) _ (C.unramified r q S aux i)
    obtain ⟨z, he⟩ := i.property
    rw [← he]
    exact (C.clean z.val).lc
  choose θ lc hθ using rest
  refine ⟨fun i => (fieldReduction p k).toAddMonoidHom.comp (θ i),
    fun i g => (lc i g).mono fun _ he => congrArg (fieldReduction p k) he, ?_⟩
  intro i g
  apply congrArg (fieldReduction p k)
  exact (SwitchSource.value_apply Subtype.val θ i (hθ i) g).trans
    (SwitchSource.value_apply id S.changeBy i.val (δ := δ) (S.actual i.val) g).symm

end ECPoints.Conductor.HaarFinite.PairSchedule

#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.unramified
#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.supported
#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.earlier_fields
