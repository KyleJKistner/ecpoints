import Bridge.ProcyclicTiltPrimeSupport

/-!
# The silent witness and every retained site on the actual prefix
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 470000
set_option maxRecDepth 8500
set_option maxErrors 6

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Trial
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

variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (d : ℕ) (π : G →* Sampling.Cyclic p (d+1))
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : PrimeSet)
    (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (hb : ∀ q, IsBadPrime E p q → q ∈ ({p} ∪ S : PrimeSet))
    {X : ℝ}

variable [Fintype ↥(MarkedSpace G X)] (K : Key G p d)

local notation "R₂" => Tilt.Record.panel p d π E S hp hG hb (X := X)

open ECPoints.Drift ECPoints.PowerLocal.Conditioning
local notation "H₂" => (R₂) K

variable (x : ↥(Tilt.Record.block p d π E S hp hG hb (X := X) K))

theorem retained_rule (q : Nat.Primes) :
    q ∈ K.fixed ↔ q ∈ ({p} ∪ S : PrimeSet) ∨
      (q ∈ MarkedData.active E p (π.comp x.val.val.val) ∧ q ∉ Set.range ((H₂).schedule x).place) := by
  have e := congrArg (fun t : Key G p d => t.fixed) (block_eq p d π E S hp hG hb K x)
  have eq : Set.range ((H₂).schedule x).place =
      (↑(Site.selected p d π E S hp hG x.val) : Set Nat.Primes) :=
    (draw p d π E S hp hG hb K x).sweep
  rw [eq,mem_coe]
  rw [show K.fixed = Tilt.Record.retained p d π E S hp hG x.val from e.symm]
  exact retained_iff p d π E S hp hG hb x.val q

theorem retained_divisor (q : Nat.Primes) (hq : q ∈ K.fixed)
    (hout : q ∉ ({p} ∪ S : PrimeSet)) :
    q.val ∣ (kwConductor (fixedField x.val.val)) :=
  project_divisor p hp hG x.val.val π
    (((retained_rule p d π E S hp hG hb K x q).mp hq).resolve_left hout).1.2.1

theorem selected_divisor (i : Fin K.m) : (((H₂).schedule x).place i).val ∣ (kwConductor (fixedField x.val.val)) :=
  project_divisor p hp hG x.val.val π
    (((H₂).schedule x).selected_active ((H₂).valid x) i).2.1

variable {C : Subgroup G} {δ : ℝ}

/-- A *single* witness outside all hidden coordinates works at every prefix. -/
theorem pivot (good : GoodSample E p S hp hG d π δ C X x.val) :
    ∃ q : Nat.Primes, q ≠ p ∧ Ramification.Good E q ∧ q ∉ K.fixed ∧
      q.val ∣ (kwConductor (fixedField x.val.val)) ∧ ∀ i : Fin K.m, ∀ a : Sampling.Cyclic p (d+1),
        ∃ g ∈ inertia q, ((H₂).schedule x).prior i (North.loc q g) = a := by
  obtain ⟨j,hj,top⟩ := good.2.2.2
  let z := reduced S (markedCoordinates p hp hG x.val)
  let q := occupant X z j
  have out : q ∉ ({p} ∪ S : PrimeSet) := Split.outside z (occupant_spec X z j).1
  have well : ¬ MarkedData.bad E p q := fun b => out (hb q b)
  have hz : MarkedData.width E p q = 0 := hj.1
  have no : q ∉ K.fixed := fun h =>
    hz.not_gt (((retained_rule p d π E S hp hG hb K x q).mp h).resolve_left out).1.2.2
  have away : q ∉ Set.range ((H₂).schedule x).place := by
    rintro ⟨i,he⟩
    exact (by rw [← he,((H₂).valid x).narrow] at hz; contradiction)
  let _ : Nontrivial (Sampling.Cyclic p (d+1)) := target_nontrivial p d
  obtain ⟨a,ha⟩ := exists_ne (1 : Sampling.Cyclic p (d+1))
  change inertiaImage p d (π.comp x.val.val.val) q = ⊤ at top
  have mem : a ∈ inertiaImage p d (π.comp x.val.val.val) q := by rw [top]; trivial
  obtain ⟨g,hg,he⟩ := mem
  refine ⟨q,fun h => well (.inl h),by_contra fun h => well (.inr h),no,
    project_divisor p hp hG x.val.val π ⟨g,hg,he.trans_ne ha⟩,?_⟩
  intro i b
  have h : b ∈ inertiaImage p d (((H₂).schedule x).prior i) q := by
    rw [((H₂).schedule x).prior_image i away,top]
    trivial
  exact h

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Trial

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Trial.retained_rule
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Trial.retained_divisor
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Trial.selected_divisor
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Trial.pivot
