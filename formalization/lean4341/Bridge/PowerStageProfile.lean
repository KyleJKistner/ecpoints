import Bridge.PowerStagePairing

/-!
# No hidden data at future selected positions

Once the fixed local characters and the successful width-one positions
are given, the entire current Selmer subspace is determined. No labels
at future positions, nor a global extension of the fixed data, enter
the definition of the current subspace.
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
local notation "X" => stage E p d α T
local notation "Y" => stage E p d α (insert q T)
local notation "F" => retainedEffective E p d α

def oppositeLine : Submodule (k) (Curve.classesAt E p q) :=
  if h : ∃ V : Submodule (k) (Curve.classesAt E p q), V ≠ (U) ∧ SelfPerp E p q V then
    h.choose
  else ⊥

include odd lcα in
theorem oppositeLine_eq (hq : q ∈ (F)) (hw : width E p q = 1) :
    oppositeLine E p q = (W) := by
  unfold oppositeLine
  have h : ∃ V : Submodule (k) (Curve.classesAt E p q), V ≠ (U) ∧ SelfPerp E p q V :=
    ⟨(W),hq.2,intrinsic_perp E p q d α lcα odd⟩
  rw [dite_eq_left h]
  exact (effective_axis E p q d α lcα odd hq hw _ h.choose_spec.2).resolve_left h.choose_spec.1

variable (B : Set Nat.Primes)
  (γ : ∀ v ∈ B, North.GLoc v →* Multiplicative (ZMod (p.val^(d+1))))
  (R : Set Nat.Primes)

/-- Use the fixed characters on B, the opposite line at successful
positions R, and the unramified condition at all other primes. -/
def historyAt (v : Nat.Primes) : Submodule (k) (Curve.classesAt E p v) :=
  if h : v ∈ B then Higher.space E p d v (localDecoded p v d (γ v h))
  else if v ∈ R then oppositeLine E p v
  else Curve.unramifiedAt E p v

def history := withConditions E p (historyAt E p d B γ R)

structure RealizesHistory : Prop where
  old : ∀ v, bad E p v → v ∈ B
  visible : ∀ v ∈ B, v ∉ T
  agrees : ∀ v (h : v ∈ B), γ v h = α.comp (North.loc v)
  successes : ∀ v ∉ B, v ∈ R ↔ v ∈ retainedEffective E p d α ∧ v ∉ T
  narrow : ∀ v ∈ R, width E p v = 1


include odd lcα in
theorem historyAt_eq (h : RealizesHistory E p d α T B γ R) :
    historyAt E p d B γ R q = stageAt E p d α T q := by
  unfold historyAt
  by_cases hb : q ∈ B
  · rw [dite_eq_left hb,h.agrees,stageAt,ite_eq_right (h.visible q hb)]
    rfl
  rw [dite_eq_right hb]
  by_cases hr : q ∈ R
  · obtain ⟨hf,ht⟩ := (h.successes q hb).mp hr
    rw [ite_eq_left hr,oppositeLine_eq E p q d α lcα odd hf (h.narrow q hr),
      stageAt,ite_eq_right ht]
  rw [ite_eq_right hr,stage_inactive E p q d α lcα odd T (mt (h.old q) hb)
    (fun he => hr ((h.successes q hb).mpr he))]

include odd lcα in
theorem history_eq (h : RealizesHistory E p d α T B γ R) :
    history E p d B γ R = (X) :=
  congrArg (withConditions E p) (funext fun v => historyAt_eq E p v d α lcα odd T B γ R h)

include odd lcα in
theorem initial_history (old : ∀ v, bad E p v → v ∈ B)
    (visible : ∀ v ∈ B, v ∉ T)
    (agrees : ∀ v (h : v ∈ B), γ v h = α.comp (North.loc v))
    (full : ∀ v ∈ active E p α, v ∈ B ∨ v ∈ T) :
    history E p d B γ ∅ = (X) := by
  apply history_eq E p d α lcα odd T B γ ∅
  refine ⟨old,visible,agrees,?_,by simp⟩
  exact fun v hv => iff_of_false (Set.notMem_empty v) (fun h => h.2 ((full v h.1.1).resolve_left hv))

end ECPoints.PowerLocal

#print axioms ECPoints.PowerLocal.oppositeLine_eq
#print axioms ECPoints.PowerLocal.history_eq
#print axioms ECPoints.PowerLocal.initial_history
