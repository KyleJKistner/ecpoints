import Bridge.PowerReplacementView
import Bridge.PowerReplacementBudget

/-!
# Ordered exposures of effective width-two sites

All assigned labels are available for verification. The old view
contains only labels and inertia at bad places and exposed effective
places. Its concluding space is the full assigned Selmer group.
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

variable {E p d} in
def Assignment.hits (A : Assignment E p d) : Finset Nat.Primes := A.kept.filter A.hit

/-- One outcome. Only effective positions selected for exposure belong in place.
The assignment may have other effective places and any number of ineffective ones. -/
structure Draw where
  A : Assignment E p d
  place : Fin m → Nat.Primes
  injective : Function.Injective place
  effective : ∀ i, A.hit (place i)
  wide : ∀ i, width E p (place i) = 2

namespace Draw
variable {E p d m} (D : Draw E p d m)

def future (i : ℕ) : Set Nat.Primes :=
  {v | ∃ j, i ≤ j.val ∧ D.place j = v}

theorem tail (i : Fin m) :
    D.future i.val = insert (D.place i) (D.future (i.val+1)) := by
  ext v
  constructor
  · rintro ⟨j,hj,rfl⟩
    rcases hj.eq_or_lt with e | h
    · rw [Fin.ext e]
      exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨j,h,rfl⟩
  · rintro (e | ⟨j,hj,rfl⟩)
    · exact ⟨i,le_rfl,e.symm⟩
    · exact ⟨j,Nat.le_of_succ_le hj,rfl⟩

theorem unmasked (i : Fin m) : D.place i ∉ D.future (i.val+1) := by
  rintro ⟨j,hj,e⟩
  exact (Nat.not_succ_le_self _) (D.injective e ▸ hj)

theorem away (i : ℕ) : p ∉ D.future i := by
  rintro ⟨j,_,e⟩
  exact (D.A.active_of_hit (D.effective j)).1 (.inl e)

theorem end_mask : D.future m = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro _ ⟨j,hj,_⟩
  exact j.isLt.not_ge hj

def view (i : ℕ) := D.A.view (D.future i)
def current (i : ℕ) := D.A.space (D.future i)
def height (i : ℕ) := finrank (k) (D.current i)

theorem read (i : ℕ) : View.space E p d (D.view i) = D.current i := D.A.read _

theorem prior (i : Fin m) :
    D.view i.val = D.A.view (insert (D.place i) (D.future (i.val+1))) := by
  rw [view,D.tail]

theorem last : D.current m = D.A.space ∅ := by rw [current,D.end_mask]

theorem total :
    D.A.hits.card = m + (D.A.outside (D.future 0)).card := by
  let Z := D.A.hits
  have h : Z.filter (fun v => v ∈ D.future 0) = Finset.univ.image D.place := by
    ext v
    constructor
    · intro hv
      obtain ⟨j,_,e⟩ := (Finset.mem_filter.mp hv).2
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ j,e⟩
    · intro hv
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
      have hmem := D.A.covers (D.place j) (.inl (D.A.active_of_hit (D.effective j)))
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmem,D.effective j⟩,j,Nat.zero_le _,rfl⟩
  have e : Z.filter (fun v => v ∉ D.future 0) = D.A.outside (D.future 0) := by
    ext v
    simp only [Z,Assignment.outside,Assignment.hits,Finset.mem_filter,and_assoc]
  have t := Finset.card_filter_add_card_filter_not (s := Z) (fun v => v ∈ D.future 0)
  rw [h,e,Finset.card_image_of_injective _ D.injective,Finset.card_univ,Fintype.card_fin] at t
  exact t.symm

theorem card_le : m ≤ D.A.hits.card := by rw [D.total]; omega

theorem outside_count :
    (D.A.outside (D.future 0)).card = D.A.hits.card - m := by
  rw [D.total,Nat.add_sub_cancel_left]

theorem start_le (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    {t : ℕ} (ht : D.A.hits.card ≤ t) :
    D.height 0 ≤ c₃ E p + 2 * (t-m) := by
  apply (D.A.initial_rank odd hi (D.future 0)).trans
  rw [D.outside_count]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right ht _)) _

end Draw
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.Draw.tail
#print axioms ECPoints.PowerLocal.Replacement.Draw.total
#print axioms ECPoints.PowerLocal.Replacement.Draw.start_le
