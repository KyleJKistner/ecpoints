import Bridge.PowerReplacementStates

/-!
# Old-history tests suffice for every assigned-label cell

Only a cell with at least one surviving child needs a frequency test.
The test counts all outcomes in that old cell, including outcomes
discarded during the current step.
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

/-- The required frequency estimate is conditional on the old state.
There is no restriction to the children retained after this step. -/
def test (i : Fin m) (ω : Ω) : Prop :=
  SingleAt (W := fun x => classesAt E p ((P.draw x).place i)) (P.bucket i ω) P.μ
    ((P.draw ω).current i.val) (fun x => restrictAt E p ((P.draw x).place i))

/-- On a cell admitting a surviving child, no mass has already been
discarded and the single-class test holds for its common old space. -/
structure Checked : Prop where
  past : ∀ i : Fin m, ∀ ω, P.alive (i.val+1) ω → ∀ x ∈ P.bucket i ω, P.alive i.val x
  frequency : ∀ i : Fin m, ∀ ω, P.alive (i.val+1) ω → P.test i ω

variable {P} (L : P.Checked)
include L

theorem Checked.survival (i : Fin m) (ω : Ω) (h : P.alive (i.val+1) ω) :
    P.alive i.val ω :=
  L.past i ω h ω ((P.mem_bucket _ _ _).mpr ⟨rfl,rfl⟩)

def Checked.cell (i : Fin m) (ω : Ω) (h : P.alive (i.val+1) ω) :
    Cell E p d (P.bucket i ω) P.μ (P.level i.val) (P.level (i.val+1))
      (P.alive i.val) (P.alive (i.val+1)) where
  prior := (P.draw ω).view i.val
  outcome x := (P.draw x).A
  place x := (P.draw x).place i
  later x := (P.draw x).future (i.val+1)
  scheduled x _ := ⟨(P.draw x).away _,(P.draw x).unmasked i⟩
  effective x _ := (P.draw x).effective i
  width_two x _ := (P.draw x).wide i
  previous x hx := ((P.mem_bucket _ _ _).mp hx).1.symm.trans ((P.draw x).prior i)
  past x hx := ⟨L.past i ω h x hx,by rw [P.prior_eq hx]; rfl⟩
  change x _ _ := rfl
  single := by rw [(P.draw ω).read]; exact L.frequency i ω h

theorem Checked.law (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (i : ℕ) (hi' : i < m) (y : P.states) :
    let s := Finset.univ.filter (fun ω => P.history i ω = y)
    (∀ ω ∈ s, ¬ P.alive (i+1) ω) ∨
      Nonempty (WideCell E p d s P.μ (P.level i) (P.level (i+1)) (P.alive i) (P.alive (i+1))) := by
  dsimp only
  by_cases h : ∃ ω, P.history i ω = y ∧ P.alive (i+1) ω
  · obtain ⟨ω,e,ha⟩ := h
    right
    rw [P.bucket_eq ⟨i,hi'⟩ ω y e]
    exact (L.cell ⟨i,hi'⟩ ω ha).wide odd hi
  · exact Or.inl (fun ω hω ha => h ⟨ω,(Finset.mem_filter.mp hω).2,ha⟩)

end Experiment
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.Experiment.Checked.cell
#print axioms ECPoints.PowerLocal.Replacement.Experiment.Checked.law
