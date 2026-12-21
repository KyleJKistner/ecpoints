import Bridge.PowerReplacementDraw
import Bridge.PowerReplacementWide
import Bridge.PowerWideLaw

/-!
# Finite histories for assigned-label exposures

A state records the old view and an optional tag for other revealed
data. The tag may live in an infinite type. Only the finite set of
states actually attained is used. Equality of states, including the
view, determines the old subspace and its rank.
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

omit [Fintype Ω] in
/-- The m-step experiment, without any probabilistic hypotheses on
the label and prime law. No normalization of μ is required. -/
structure Experiment (Ω Γ : Type) where
  draw : Ω → Draw E p d m
  μ : Ω → ℚ
  nonneg : ∀ ω, 0 ≤ μ ω
  tag : ℕ → Ω → Γ
  alive : ℕ → Ω → Prop

namespace Experiment
variable {E p d m} (P : Experiment E p d m Ω Γ)

def state (i : ℕ) (ω : Ω) := ((P.draw ω).view i,P.tag i ω)

def states := Set.range (fun z : Fin (m+1) × Ω => P.state z.1.val z.2)

def history (i : ℕ) (ω : Ω) : P.states :=
  ⟨P.state (min i m) ω,⟨⟨min i m,Nat.lt_succ_of_le (min_le_right _ _)⟩,ω⟩,rfl⟩

abbrev finiteStates : Fintype P.states :=
  (Set.finite_range (fun z : Fin (m+1) × Ω => P.state z.1.val z.2)).fintype

def bucket (i : Fin m) (ω : Ω) : Finset Ω :=
  Finset.univ.filter (fun x => P.state i.val x = P.state i.val ω)

def level (i : ℕ) (ω : Ω) := (P.draw ω).height i

omit [Fintype Ω] in
theorem history_eq (i : Fin m) (ω x : Ω) :
    P.history i.val x = P.history i.val ω ↔ P.state i.val x = P.state i.val ω := by
  rw [Subtype.ext_iff]
  simp only [history,min_eq_left i.isLt.le]

theorem mem_bucket (i : Fin m) (ω x : Ω) :
    x ∈ P.bucket i ω ↔ (P.draw x).view i.val = (P.draw ω).view i.val ∧
      P.tag i.val x = P.tag i.val ω := by
  simp only [bucket,Finset.mem_filter,Finset.mem_univ,true_and,state,Prod.mk.injEq]

theorem bucket_eq (i : Fin m) (ω : Ω) (y : P.states) (h : P.history i.val ω = y) :
    Finset.univ.filter (fun x => P.history i.val x = y) = P.bucket i ω := by
  subst y
  ext x
  simp only [bucket,Finset.mem_filter,P.history_eq]

theorem prior_eq {i : Fin m} {ω x : Ω} (h : x ∈ P.bucket i ω) :
    View.space E p d ((P.draw ω).view i.val) = (P.draw x).current i.val := by
  rw [← ((P.mem_bucket _ _ _).mp h).1,(P.draw x).read]

theorem old_eq {i : Fin m} {ω x : Ω} (h : x ∈ P.bucket i ω) :
    P.level i.val x = P.level i.val ω := by
  unfold level Draw.height
  rw [← P.prior_eq h,(P.draw ω).read]

omit [Fintype Ω] in
theorem terminal (ω : Ω) : P.level m ω = finrank (k) ((P.draw ω).A.space ∅) :=
  congrArg (fun W : Submodule (k) (residualH1 E p) => finrank (k) W) (P.draw ω).last

end Experiment
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.Experiment.bucket_eq
#print axioms ECPoints.PowerLocal.Replacement.Experiment.prior_eq
#print axioms ECPoints.PowerLocal.Replacement.Experiment.terminal
