import Bridge.CommonHistoryRestricted

/-!
# Every prior character factors through the support without auxiliary marks

The argument of HaarFiniteJetFieldSupport needs only the inclusion of
the earlier primes. Each such prime belongs to the cut as well.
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
    (S : SwitchSource E χ δ) (aux : S.Auxiliary) (P : (C.step r q S aux).Cut)

local notation "B" => C.retained r q S aux
local notation "T" => Set.range (previous place r q)
local notation "D" => S.fieldInput aux

theorem cut_unramified (i : (T)) (v : Nat.Primes) (hv : v ∉ P.support) :
    ¬IsRamifiedAt v (δ i.val) := by
  intro hr
  obtain ⟨z, he⟩ := i.property
  rw [← he] at hr
  exact hv (P.contains (P.includes ((earlierPrimes_mem (previous place r q) C.left C.right v).mpr
    ⟨z, ((C.clean z.val).ramified_iff v).mp hr⟩)))

theorem cut_supported {R : Type} [CommRing R]
    (u : I → R[ε]) (off : ∀ i, i ∉ (T) → (u i).fst = 0) :
    SwitchInput.Supported E p (D) u P.support := by
  intro v hv g hg i hi
  have hm : i ∈ (T) := Classical.byContradiction (fun h => hi (off i h))
  have ho : δ i (North.loc v g) = 1 := Classical.byContradiction fun h =>
    C.cut_unramified r q S aux P ⟨i,hm⟩ v hv ⟨g,hg,h⟩
  have he := (Higher.factors_loc p k (decode p k (δ i)) (S.changeBy i) (S.actual i)
    v g).trans (decode_zero_of_one _ _ ho)
  exact (congrArg (fieldReduction p k) he).trans (map_zero _)

theorem cut_fields :
    ∃ ψ : (T) → Additive (GKS (supQ P.support)) →+ Fin p.val,
      (∀ i, LC₁ (𝓝) (fun g => ψ i (.ofMul g))) ∧
      ∀ i : (T), ∀ g : North.GQ,
        ψ i (.ofMul (π P.support g)) = (D).ψ i.val (.ofMul (π S.sites g)) := by
  have rest (i : (T)) : Higher.Factors p k (decode p k (δ i.val)) P.support := by
    apply factors_on (δ i.val) _ (C.cut_unramified r q S aux P i)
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

#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.cut_unramified
#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.cut_supported
#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.cut_fields
