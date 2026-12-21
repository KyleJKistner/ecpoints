import Bridge.PowerOneChange

/-!
# Intermediate Selmer structures in a width-one exposure

The mask T consists of primes still to be exposed. Give them the
unramified condition. All other conditions use the final character.
Intermediate structures need no global character realizing them.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 205000
namespace ECPoints.PowerLocal
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open ECPoints.Global.NorthBridge
open ECPoints.Local.Points
open Selmer Primitive ContinuousFibre ArithDual.Audit ResidualRows
open scoped Matrix Topology ECPoints.Tate Fin.CommRing

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes)
open Module ECPoints.PrimePowerSwitch
open scoped Classical
variable (d : ℕ) (K : Coef.Model p.val (p.val^(d+1)))
  (α : North.GQ →* Multiplicative (ZMod (p.val^(d+1))))

local notation "W" => localSpace E p q d α
local notation "U" => Curve.unramifiedAt E p q
local notation "k" => ZMod p
local notation "A" => Higher.tupleSel E p d (decoded p d α)

open MarkedData
local notation "C" => Multiplicative (ZMod (p.val^(d+1)))
variable (lcα : IsLocallyConstant α) (odd : 3 ≤ p.val)
open Filter
variable (T : Set Nat.Primes)
local notation "r" => Curve.restrictAt E p q

def stageAt (v : Nat.Primes) :=
  if v ∈ T then Curve.unramifiedAt E p v else localSpace E p v d α

def stage := withConditions E p (stageAt E p d α T)

def retainedEffective : Set Nat.Primes :=
  {v | v ∈ active E p α ∧ localSpace E p v d α ≠ Curve.unramifiedAt E p v}

local notation "X" => stage E p d α T
local notation "Y" => stage E p d α (insert q T)
local notation "F" => retainedEffective E p d α

theorem stage_end : stage E p d α ∅ = (A) := by
  unfold stage Higher.tupleSel
  apply congrArg (withConditions E p)
  funext v
  unfold stageAt
  exact ite_eq_right (Set.notMem_empty _)

theorem mem_stage (x : Curve.residualH1 E p) :
    x ∈ (X) ↔ ∀ v, Curve.restrictAt E p v x ∈ stageAt E p d α T v :=
  mem_withConditions E p _ x

include odd lcα in
theorem active_finite : (active E p α).Finite := by
  obtain ⟨D⟩ := exists_presentation E p d α odd lcα
  exact D.finite.subset (fun v hv => (D.site v hv).property)

include odd lcα in
theorem effective_finite : (F).Finite :=
  (active_finite E p d α lcα odd).subset (fun _ h => h.1)

include odd lcα in
theorem effective_iff (h : q ∈ active E p α) {j : ℕ}
    (card : Nat.card (inertiaImage p d α q) = p.val^j)
    (f : GLoc q) (hf : Froben q f) :
    q ∈ (F) ↔ effective p q d K α j f := by
  have hs := (intrinsic_split E p q d K α odd lcα h card f hf).2
  exact ⟨fun he => by_contra fun n => he.2 (hs.mpr n),fun he => ⟨h,fun eq => hs.mp eq he⟩⟩

include odd lcα in
theorem stage_inactive (hb : ¬ bad E p q) (ht : q ∉ (F) \ T) :
    stageAt E p d α T q = (U) := by
  unfold stageAt
  split
  · rfl
  · next h =>
      by_cases act : q ∈ active E p α
      · exact by_contra fun he => ht ⟨⟨act,he⟩,h⟩
      · exact intrinsic_inactive E p q d α lcα odd hb act


include odd lcα in
theorem stage_finite : Finite (X) := by
  obtain ⟨D⟩ := exists_presentation E p d α odd lcα
  apply Curve.finite_subspace
  filter_upwards [D.finite.compl_mem_cofinite] with v hv
  intro x hx
  have hxv := (mem_stage E p d α T x).mp hx v
  rw [stage_inactive E p v d α lcα odd T] at hxv
  · exact hxv
  · exact fun hb => hb.elim (fun h => hv (h.symm ▸ D.hp)) (fun h => h (D.good v hv))
  · exact fun h => hv (D.site v h.1.1).property

theorem stage_off {v : Nat.Primes} (h : v ≠ q) :
    stageAt E p d α (insert q T) v = stageAt E p d α T v := by
  unfold stageAt
  simp only [Set.mem_insert_iff,h,false_or]

theorem stage_unchanged (hb : ¬ bad E p q) (hn : q ∉ (F)) (lc : IsLocallyConstant α)
    (hp : 3 ≤ p.val) : (Y) = (X) := by
  unfold stage
  apply congrArg (withConditions E p)
  funext v
  by_cases h : v = q
  · subst v
    rw [stage_inactive E p q d α lc hp T hb (fun h => hn h.1)]
    exact ite_eq_left (Set.mem_insert _ _)
  · exact stage_off E p q d α T h

theorem stage_strict : (Y) ⊓ LinearMap.ker (r) = (X) ⊓ LinearMap.ker (r) := by
  ext x
  rw [Submodule.mem_inf,Submodule.mem_inf,LinearMap.mem_ker,mem_stage,mem_stage]
  constructor
  · rintro ⟨hx,he⟩
    refine ⟨fun v => ?_,he⟩
    by_cases h : v = q
    · subst v
      rw [he]; exact Submodule.zero_mem _
    rw [← stage_off E p q d α T h]
    exact hx v
  · rintro ⟨hx,he⟩
    refine ⟨fun v => ?_,he⟩
    by_cases h : v = q
    · subst v
      rw [he]; exact Submodule.zero_mem _
    rw [stage_off E p q d α T h]
    exact hx v

include odd lcα in
theorem stage_balance :
    finrank (k) (Y) + finrank (k) ((X).map (r)) =
      finrank (k) (X) + finrank (k) ((Y).map (r)) := by
  let := stage_finite E p d α lcα odd T
  let := stage_finite E p d α lcα odd (insert q T)
  exact dimension_balance (r) (Y) (X) (stage_strict E p q d α T)

end ECPoints.PowerLocal

#print axioms ECPoints.PowerLocal.stage_end
#print axioms ECPoints.PowerLocal.effective_iff
#print axioms ECPoints.PowerLocal.stage_finite
#print axioms ECPoints.PowerLocal.stage_balance
