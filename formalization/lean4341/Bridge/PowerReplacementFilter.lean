import Bridge.PowerReplacementKnown
import Bridge.PowerReplacementBlock

/-!
# Initial cuts remove entire old cells

The tests need only hold in histories passing the cut. Restricting to
those outcomes preserves both sums in every required frequency test
exactly, without dividing by the probability of the cut.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 430000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 110000
open OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix Selmer Filter
open scoped MatrixGroups Matrix Classical Topology
namespace ECPoints.PowerLocal.Replacement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Global.NorthBridge
open MarkedData Module

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (d : ℕ)
local notation "M" => p.val ^ (d+1)
local notation "C" => Multiplicative (ZMod (M))
local notation "k" => ZMod p
variable (m : ℕ)
variable {Ω Γ : Type} [Fintype Ω]

namespace Experiment
variable {E p d m} (P : Experiment E p d m Ω Γ)
variable (good : Ω → Prop)

/-- A cut that never splits a cell used in the subsequent exposure. -/
def Observable : Prop :=
  ∀ (i : Fin m) (ω x : Ω), x ∈ P.bucket i ω → good ω → good x

theorem observable_count (t : ℕ) :
    P.Observable (fun ω => (P.draw ω).A.hits.card ≤ t) := by
  intro i ω x hx hw
  rw [P.total_eq hx]
  exact hw

def keep : Experiment E p d m {ω // good ω} Γ where
  draw x := P.draw x.val
  μ x := P.μ x.val
  nonneg x := P.nonneg x.val
  tag i x := P.tag i x.val
  alive i x := P.alive i x.val

variable [DecidablePred good]

theorem kept_iff (i : Fin m) (ω x : {ω // good ω}) :
    x ∈ (P.keep good).bucket i ω ↔ x.val ∈ P.bucket i ω.val := by
  rw [(P.keep good).mem_bucket,P.mem_bucket]
  rfl

theorem sum_kept (obs : P.Observable good) (i : Fin m) (ω : {ω // good ω}) (f : Ω → ℚ) :
    (∑ x ∈ (P.keep good).bucket i ω, f x.val) = ∑ x ∈ P.bucket i ω.val, f x := by
  refine Finset.sum_bij (fun x _ => x.val) (fun x h => (P.kept_iff good i ω x).mp h)
    (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
  intro x hx
  let y : {ω // good ω} := ⟨x,obs i ω.val x hx ω.property⟩
  exact ⟨y,(P.kept_iff good i ω y).mpr hx,rfl⟩

/-- An initial cut can precede all tests. Surviving children are always
compared to the whole old cell. -/
structure CheckedOn : Prop where
  past : ∀ i : Fin m, ∀ ω, good ω → P.alive (i.val+1) ω → ∀ x ∈ P.bucket i ω, P.alive i.val x
  frequency : ∀ i : Fin m, ∀ ω, good ω → P.alive (i.val+1) ω → P.test i ω

variable {P good}

omit [DecidablePred good] in
theorem Checked.on (L : P.Checked) (good : Ω → Prop) : P.CheckedOn good :=
  ⟨fun i ω _ ha => L.past i ω ha,fun i ω _ ha => L.frequency i ω ha⟩

theorem CheckedOn.keep (L : P.CheckedOn good) (obs : P.Observable good) : (P.keep good).Checked := by
  constructor
  · intro i ω ha x hx
    exact L.past i ω.val ω.property ha x.val ((P.kept_iff _ i ω x).mp hx)
  intro i ω ha u hu ne
  let f (x : Ω) := if restrictAt E p ((P.draw x).place i) u = 0 then P.μ x else 0
  change (Fintype.card (k) : ℚ)^2 * (∑ x ∈ (P.keep good).bucket i ω, f x.val) ≤
    (1 + 4/45 * ((Fintype.card (k) : ℚ)-1)) * ∑ x ∈ (P.keep good).bucket i ω, P.μ x.val
  rw [P.sum_kept good obs i ω f,P.sum_kept good obs i ω P.μ]
  exact L.frequency i ω.val ω.property ha u hu ne

end Experiment
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.Experiment.observable_count
#print axioms ECPoints.PowerLocal.Replacement.Experiment.CheckedOn.keep
