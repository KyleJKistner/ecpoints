import Bridge.HaarFiniteJetScheduleActions
import Bridge.CommonHistoryBasis

/-!
# Common old recordings for the scheduled prime-power tests
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8700
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite

open OAI.NumberTheory.Transcendence Arith
open OAI.NumberTheory.RankCircuits.XL Reef North
open ECPoints.Global.Arithmetic (supQ)
open ECPoints.Global ECPoints.Global.NorthBridge ECPoints.Curve
open Selmer Selmer.Primitive Selmer.SwitchRing ReadRing DualNumber TrivSqZeroExt ResidualRows Matrix
open scoped Classical Fin.CommRing ECPoints.Tate

variable {p : Nat.Primes} {k j l d : ℕ} {Γ I : Type} [Group Γ]
    (place : Fin j × Fin l ↪ I) (q : Fin j × Fin l) (V : ResidualMatrix p d)
    (ψ : I → Additive Γ →+ Fin (p.val ^ (k + 1))) (r : Fin j × Fin l → ℕ)

open ECPoints.Global.Prime.Excision
open Selmer.SwitchRing.Frame (Two)

namespace PairSchedule

variable [Fintype I] {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {χ : ProfileChar p k} {δ : I → ProfileChar p k}
    {place} (C : PairSchedule E δ place) (S : SwitchSource E χ δ)
    (aux : S.Auxiliary)
    (K : Coef.Model p.val (p.val ^ (k + 1)))

attribute [local instance] arrayStar
open ECPoints.Global.RelativeVariety Residues ECPoints.PrimePowerSwitch
open Selmer.SwitchRing.Frame.Arithmetic
local notation "Q" => C.step r q S aux
local notation "B" => C.retained r q S aux
local notation "T" => Set.range (previous place r q)
local notation "R" => OldRing p r q
local notation "J" => oldArrayTest place q V S.changeBy r
local notation "A" => Higher.matrix E p k S.prime S.good K S.baseline



private theorem sparse {Λ Y : Type} [Fintype Λ] [CommRing Y]
    (D₀ : SwitchInput E p I)
    (u : I → Y[ε]) (sq : ∀ i, u i ^ 2 = 0) (ch : (p.val : Y[ε]) = 0)
    (i : Λ ↪ I) (x : Λ → Y) (hx : ∀ t, x t ^ 2 = 0) (hy : (p.val : Y) = 0)
    (ζ : Λ → Additive North.GQ →+ Fin p.val)
    (active : ∀ t, (u (i t)).fst = x t) (off : ∀ a, a ∉ Set.range i → (u a).fst = 0)
    (he : ∀ t g, D₀.ψ (i t) (.ofMul (π D₀.s g)) = ζ t (.ofMul g)) :
    SwitchInput.rawWeight E p D₀ u sq ch = («prefix» x hx hy).comp (ν ζ) := by
  apply MonoidHom.ext
  intro g
  change (SwitchInput.weight p u sq ch (ν D₀.ψ (π D₀.s g))) = «prefix» x hx hy (ν ζ g)
  rw [SwitchInput.weight,prefix_apply,prefix_apply,← Finset.prod_subset (Finset.subset_univ (Finset.univ.map i))]
  · rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [active]
    exact congrArg (fun z : Fin p.val => 1 + (-z).val • x t) (he t g)
  · intro a _ ha
    have h : a ∉ Set.range i := by
      rintro ⟨v,rfl⟩
      exact ha (Finset.mem_map.mpr ⟨v,Finset.mem_univ v,rfl⟩)
    rw [off a h,smul_zero,add_zero]

def priorWeight (p : Nat.Primes) (k : ℕ)
    (η : ↥(earlier r q) → ProfileChar p k) : North.GQ →* OldRing p r q :=
  («prefix» (variableAt (ZMod p.val) (↥(earlier r q)) (j-1))
    (fun i => by rw [pow_two,square])
    (by
      simpa only [map_natCast,map_zero] using congrArg
        (algebraMap (ZMod p.val) (OldRing p r q)) (ZMod.natCast_self p.val))).comp
    (ν (fun i => (fieldReduction p k).toAddMonoidHom.comp (decode p k (η i))))

local notation "D" => S.fieldInput aux
local notation "θ" => priorWeight q r p k (δ ∘ previous place r q)

theorem schedule_weight :
    SwitchInput.rawWeight E p (D) (J).t (J).sq (dual_char p (R)) = θ := by
  unfold priorWeight
  exact sparse (D) (J).t (J).sq (dual_char p (R)) (previousPositions place q r)
    _ _ _ _ (oldArrayTest_variable place q V S.changeBy r)
    (oldArrayTest_absent place q V S.changeBy r)
    (fun i g => congrArg (fieldReduction p k)
      (SwitchSource.value_apply id S.changeBy (place i.val) (δ := δ)
        (S.actual (place i.val)) g))

end PairSchedule
end ECPoints.Conductor.HaarFinite
#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.schedule_weight
