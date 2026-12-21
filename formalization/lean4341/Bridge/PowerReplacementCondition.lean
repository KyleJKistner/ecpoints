import Bridge.PowerReplacementCells

/-!
# Conditioning on a supplied observable history

An analytic frequency estimate may condition on an interval history
with more information than the old Selmer space. Verify that it fixes
the exposed sites, their assigned labels and their inertia restrictions.
Then the actual old view adds no conditioning. The checked criterion
uses the mass of the full original fibre of that interval history.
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

def fibre (i : Fin m) (ω : Ω) := Finset.univ.filter (fun x => P.tag i.val x = P.tag i.val ω)

omit [Fintype Ω] in
def Known : Prop := ∀ (i : Fin m) (ω x : Ω), P.tag i.val x = P.tag i.val ω →
  (P.draw x).A.Match ((P.draw x).future i.val) (P.draw ω).A ((P.draw ω).future i.val)

theorem bucket_fibre (known : P.Known) (i : Fin m) (ω : Ω) :
    P.bucket i ω = P.fibre i ω := by
  ext x
  simp only [P.mem_bucket,fibre,Finset.mem_filter,Finset.mem_univ,true_and]
  exact and_iff_right_iff_imp.mpr fun ht =>
    (P.draw x).A.same_view _ _ _ (known i ω x ht)

/-- A tolerance for the one nonzero class test. -/
def tolerance (p : Nat.Primes) : ℚ :=
  (1 + 4/45 * ((p.val:ℚ)-1)) / (p.val:ℚ)^2

def Frequency (i : Fin m) (ω : Ω) : Prop :=
  ∀ x ∈ (P.draw ω).current i.val, x ≠ 0 →
    (∑ y ∈ P.fibre i ω, if restrictAt E p ((P.draw y).place i) x = 0 then P.μ y else 0) ≤
      tolerance p * ∑ y ∈ P.fibre i ω, P.μ y

theorem check (known : P.Known)
    (past : ∀ i : Fin m, ∀ ω, P.alive (i.val+1) ω → ∀ x,
      P.tag i.val x = P.tag i.val ω → P.alive i.val x)
    (law : ∀ i : Fin m, ∀ ω, P.alive (i.val+1) ω → P.Frequency i ω) :
    P.Checked := by
  constructor
  · intro i ω ha x hx
    exact past i ω ha x ((P.mem_bucket i ω x).mp hx).2
  intro i ω ha
  unfold test
  rw [P.bucket_fibre known i ω]
  intro x hx ne
  have h := law i ω ha x hx ne
  have hp : (0:ℚ) < p.val := by exact_mod_cast p.property.pos
  rw [tolerance,div_mul_eq_mul_div] at h
  rw [ZMod.card,mul_comm]
  exact (le_div_iff₀ (pow_pos hp _)).mp h

end Experiment
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.Experiment.bucket_fibre
#print axioms ECPoints.PowerLocal.Replacement.Experiment.check
