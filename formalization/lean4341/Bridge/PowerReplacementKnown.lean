import Bridge.PowerReplacementStates

/-!
# The initial count cut is observable at every step

At time i the count of unmasked effective places is exactly the
number outside the original list plus i. In particular two outcomes
in one old cell have the same total count. Keeping only outcomes
passing a total-count cut removes entire old cells.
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

namespace Assignment
variable {E p d} (A : Assignment E p d) (T : Set Nat.Primes)

theorem active_visible (v : Nat.Primes) :
    v ∈ A.outside T ↔ ¬ bad E p v ∧ A.view T v ≠ none := by
  rw [A.mem_outside]
  constructor
  · rintro ⟨h,ht⟩
    have hseen : v ∈ A.seen T := ⟨ht,Or.inr h⟩
    exact ⟨(A.active_of_hit h).1,by rw [view,dite_eq_left hseen]; exact Option.some_ne_none _⟩
  · rintro ⟨hb,he⟩
    have hv : v ∈ A.seen T := by_contra fun h => he (dite_eq_right h)
    exact ⟨hv.2.resolve_left hb,hv.1⟩

theorem outside_eq {A' : Assignment E p d} {T' : Set Nat.Primes}
    (h : A.view T = A'.view T') : A.outside T = A'.outside T' := by
  ext v
  rw [A.active_visible,A'.active_visible,h]

end Assignment
namespace Draw
variable {E p d m} (D : Draw E p d m)

theorem outside_step (i : Fin m) :
    D.A.outside (D.future (i.val+1)) = insert (D.place i) (D.A.outside (D.future i.val)) := by
  ext v
  rw [Finset.mem_insert,D.tail,D.A.mem_outside,D.A.mem_outside,Set.mem_insert_iff]
  by_cases he : v = D.place i
  · subst v
    exact iff_of_true ⟨D.effective i,D.unmasked i⟩ (Or.inl rfl)
  simp only [he,false_or]

theorem outside_succ (i : Fin m) :
    (D.A.outside (D.future (i.val+1))).card = (D.A.outside (D.future i.val)).card + 1 := by
  rw [D.outside_step]
  apply Finset.card_insert_of_notMem
  intro hv
  exact ((D.A.mem_outside _ _).mp hv).2 ⟨i,le_rfl,rfl⟩

theorem outside_at (i : ℕ) (h : i ≤ m) :
    (D.A.outside (D.future i)).card = (D.A.outside (D.future 0)).card + i := by
  induction i with
  | zero => exact (Nat.add_zero _).symm
  | succ i ih =>
    have e := D.outside_succ ⟨i,h⟩
    exact e.trans (congrArg (·+1) (ih (Nat.le_of_succ_le h)))

theorem total_at (i : ℕ) (h : i ≤ m) :
    D.A.hits.card = (m-i) + (D.A.outside (D.future i)).card := by
  rw [D.total,D.outside_at i h]
  omega

theorem same_total {D' : Draw E p d m} {i : ℕ} (hi : i ≤ m)
    (h : D.view i = D'.view i) : D.A.hits.card = D'.A.hits.card := by
  rw [D.total_at i hi,D'.total_at i hi,D.A.outside_eq _ (A' := D'.A) (T' := D'.future i) h]

end Draw
namespace Experiment
variable {E p d m} (P : Experiment E p d m Ω Γ)

theorem total_eq {i : Fin m} {ω x : Ω} (h : x ∈ P.bucket i ω) :
    (P.draw x).A.hits.card = (P.draw ω).A.hits.card :=
  (P.draw x).same_total i.isLt.le ((P.mem_bucket _ _ _).mp h).1

end Experiment
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.Draw.total_at
#print axioms ECPoints.PowerLocal.Replacement.Experiment.total_eq
