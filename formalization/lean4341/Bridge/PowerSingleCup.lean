import Bridge.PowerLocalPairing
import Bridge.PrimeReciprocity

/-!
# Vanishing at a single remaining place by scalar reciprocity

The forward implication uses no compact duality for E[p], no global
fixed-vector hypothesis, and no irreducibility. Only the injective
local scalar invariants and the global scalar sum enter the proof.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 180000
namespace ECPoints.PowerLocal
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open ECPoints.Global ECPoints.Global.NorthBridge
open ECPoints.Curve
open Selmer Primitive Bar Boundary ContinuousFibre ArithDual ResidualRows FibreSubgroup
open scoped Classical Matrix Topology ECPoints.Tate

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  {s : Set Nat.Primes} (hs : Allowed E p s) (hp : p ∈ s) (M : Prime.Marks s)
local notation "b₀" => coordinates p
local notation "f" => volume p (b₀)
local notation "A" => Prime.sites point M
local notation "R" => action E p hs
local notation "G" => diagram E p hs M
local notation "H" => Prime.globalConditions hp
local notation "Z" => cycles (R) (𝓝)
local notation "sim" => action_sim E p hs (b₀) hp

theorem local_vanish (v : s) (x y : (Z)) :
    Prime.localization point hp v
        ((H).cls (localCycle (G).act («f» := f) (sim) x y)) = 0 ↔
      localPairing E p v.val (b₀)
        (restrictAt E p v.val (inflate E p hs ((boundaries (R) (𝓝)).mkQ x)))
        (restrictAt E p v.val (inflate E p hs ((boundaries (R) (𝓝)).mkQ y))) = 0 := by
  unfold Prime.localization localPairing
  erw [ScalarRealization.res_cls,ScalarRealization.Conditions.cls_zero,
    inflate_mk,inflate_mk,restrictAt_mk,restrictAt_mk,localCup_apply,
    ScalarRealization.Conditions.cls_zero]
  change (∃ b, LC₁ (𝓝) b ∧ d₁ ((Prime.character hp).comp (Prime.loc point s v.val)) b =
    fun g h => cup11 (f) (R) x.val y.val ((A).loc v g) ((A).loc v h)) ↔
    ∃ b, LC₁ (𝓝) b ∧ d₁ (localScalar p v.val) b = cup11 (f) (localRep E p v.val)
      (restrictedCycle E p v.val (inflateCycle E p hs x)).val
      (restrictedCycle E p v.val (inflateCycle E p hs y)).val
  erw [Prime.scalar,inflate_at E p hs M x,inflate_at E p hs M y,← action_prime E p hs v.val]
  rfl


include hs M hp in
theorem single_vanish [Fintype s] (odd : 3 ≤ p.val) (w : s)
    (x y : residualH1 E p)
    (hx : x ∈ unramifiedOutside E p s) (hy : y ∈ unramifiedOutside E p s)
    (h : ∀ v : s, v ≠ w → localPairing E p v.val (b₀)
      (restrictAt E p v.val x) (restrictAt E p v.val y) = 0) :
    localPairing E p w.val (b₀) (restrictAt E p w.val x) (restrictAt E p w.val y) = 0 := by
  rw [← inflate_range E p hs] at hx hy
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨y,rfl⟩ := hy
  obtain ⟨a,rfl⟩ := (boundaries (R) (𝓝)).mkQ_surjective x
  obtain ⟨b,rfl⟩ := (boundaries (R) (𝓝)).mkQ_surjective y
  let z := (H).cls (localCycle (G).act («f» := f) (sim) a b)
  have e := Prime.global_sum point hp odd z
  rw [Finset.sum_eq_single w] at e
  · apply (local_vanish E p hs hp M w a b).mp
    apply Prime.invariant_injective point hp odd w
    rw [map_zero]
    exact e
  · intro v _ hv
    have hv₁ : Prime.localization point hp v z = 0 :=
      (local_vanish E p hs hp M v a b).mpr (h v hv)
    rw [hv₁,map_zero]
  · simp

end ECPoints.PowerLocal

#print axioms ECPoints.PowerLocal.local_vanish
#print axioms ECPoints.PowerLocal.single_vanish
