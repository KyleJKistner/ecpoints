import Bridge.ProcyclicTiltApplyCompare
import Bridge.ProcyclicTiltModeScreen

/-!
# Only occupied slots and actual prefixes need to be tested
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Application
open Filter Finset
open scoped Topology Classical



open ECPoints.PowerLocal ECPoints.PowerLocal.Replacement ECPoints.PowerLocal.Box
open ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record
open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Conductor.HaarFinite.Tame
open ECPoints.Global.NorthBridge ECPoints.Statement
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
attribute [local instance] isGalois_fixedField
set_option synthInstance.maxHeartbeats 300000


open ECPoints.Exclusion ECPoints.Drift
open ECPoints.Curve.Record (Cycle UnramClass classes)
variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (d : ℕ) (π : G →* Sampling.Cyclic p (d+1))
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : PrimeSet)
    (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (hb : ∀ q, IsBadPrime E p q → q ∈ ({p} ∪ S : PrimeSet))
    {X : ℝ}
variable [Fintype ↥(MarkedSpace G X)] (K : Key G p d)
local notation "H₂" => Tilt.Record.panel p d π E S hp hG hb (X := X) K
variable (x : ↥(Tilt.Record.block p d π E S hp hG hb (X := X) K)) (i : Fin K.m)
local notation "R₃" => Tree.Ordered.schedule (H₂) x
local notation "N₃" => kwConductor (fixedField x.val.val)
local notation "r₃" => reduced S (markedCoordinates p hp hG x.val)
local notation "k₃" => PowerLocal.Pivot.degree p d π (K.C i)
local notation "ξ₃" => Schedule.prior (R₃) i
local notation "S₃" => (singleton p ∪ S : PrimeSet)
local notation "a₈" => Intervals.a X (K.band i)
local notation "b₈" => Intervals.b X (K.band i)

open ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier
local notation "D₁" => ((Fourier.size p d (Nat.card G)) : ℝ)
local notation "θ₁" => probability p d π (Key.C K i)
variable (ready : BoxReady X (reduced S (markedCoordinates p hp hG x.val)))
    {δ c M : ℝ} {C : Subgroup G} (hi : (residual E p).IsIrreducible)
    (good : GoodSample E p S hp hG d π δ C X x.val)
    {err : ℝ → ℝ} (aff : Affordable ({p} ∪ S) (Nat.card G) c M X err)

include ready in
theorem feasible : Feasible p d π E K i := by
  obtain ⟨⟨q,g⟩,h⟩ := Slot.assignment p d π E S hp hG hb K x i
  obtain ⟨_,out,_,_,hw,gen,hg,read⟩ := (Slot.eligibility p d π E S X K i).mp h
  exact ⟨q,⟨g,gen⟩,fun e => out (mem_union_left _ (mem_singleton.mpr e)),
    (Slot.all_disjoint p d π E S hp hG hb K x ready i q g h).1,hw,hg,
    (read_iff p d π K i q g hg).mpr read⟩

include ready in
theorem low {t : ℝ} (ht : t ∈ ({a₈,b₈} : Set ℝ)) : Selected.lower X ≤ t := by
  obtain ⟨hl,_,le,_⟩ := Interval.exact_interval p d π E S hp hG hb K x ready i
  rcases Set.mem_insert_iff.mp ht with h|h
  · exact h.symm ▸ hl
  exact (Set.mem_singleton_iff.mp h).symm ▸ hl.trans le

include x in
theorem inertia_order :
    ∃ j n, (k₃) = j+1 ∧ j ≤ n ∧ j ≤ d ∧ InertiaType π (K.C i) n j := by
  obtain ⟨cyc,active⟩ := (Margin.mem_active π).mp (Trial.slot_active p d π E S hp hG hb K x i)
  obtain ⟨n,hn⟩ := PowerLocal.Pivot.cyclic_card p (K.C i) hG cyc
  have pos := (PowerLocal.Pivot.degree_pos_iff p d π (K.C i)).mpr active
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have le := PowerLocal.Pivot.degree_le_height p d π (K.C i) hn
  have cap := (PowerLocal.Pivot.degree_spec p d π (K.C i)).1
  rw [hj] at le cap
  exact ⟨j,n,hj,Nat.le_of_succ_le_succ le,Nat.le_of_succ_le_succ cap,
    ((mem_cyclicSubgroups G).mp cyc).2,hn,
    (PowerLocal.Pivot.card_map p d π (K.C i)).trans (congrArg (p.val ^ ·) hj)⟩

def Candidate (err : ℝ → ℝ) : Prop :=
  ∀ n, Nat.card (K.C i) = p.val ^ (n+1) → ∀ j, (k₃) = j+1 →
    ∀ t ∈ ({a₈,b₈} : Set ℝ),
      RationalRates E p d j n K.fixed (ξ₃) (m := 0) Fin.elim0 t (err t) ∧
      ∀ (w : (H₂).Witness i x) (z : Fin 2 → Cycle E p), classes E p z = w.pair →
        RationalRates E p d j n K.fixed (ξ₃) z t (err t)

theorem candidate (h : Modes.Tests p d π E S hp hG hb K x i err) :
    Candidate p d π E S hp hG hb K x i err := by
  intro n hn j hj t ht
  have h' := h n hn t ht
  rw [hj] at h'
  exact ⟨rational_of_rates _ _ _ _ _ _ _ _ _ h'.1,
    fun w z hz => rational_of_rates _ _ _ _ _ _ _ _ _ (h'.2 w z hz)⟩

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Application

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Application.feasible
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Application.low
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Application.inertia_order
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Application.candidate
