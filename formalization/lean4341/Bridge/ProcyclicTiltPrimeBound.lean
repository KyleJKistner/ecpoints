import Bridge.ProcyclicTiltPrimePivot
import Bridge.ProcyclicTiltPrimeWitness

/-!
# Restricted discriminant support for the two actual old classes
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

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

local notation "R₂" => panel p d π E S hp hG hb (X := X)

open ECPoints.Drift ECPoints.PowerLocal.Conditioning
local notation "H₂" => (R₂) K

variable (x : ↥(Tilt.Record.block p d π E S hp hG hb (X := X) K))
local notation "R₃" => Tree.Ordered.schedule (H₂) x
local notation "N₃" => kwConductor (fixedField x.val.val)
local notation "full₃" => π.comp x.val.val.val

variable (i : Fin K.m) (y : ↥(Tilt.Record.block p d π E S hp hG hb (X := X) K))
    (hy : y ∈ prefixCell p d π E S hp hG hb K x i)
local notation "U₃" => Tree.Ordered.schedule (H₂) y
local notation "q₃" => Schedule.place (U₃) i
local notation "k₃" => Pivot.degree p d π (K.C i)
local notation "ξ₃" => Schedule.prior (R₃) i
open ECPoints.Curve.Record (Cycle classes values fieldOf UnramClass level_support)
open Selmer.FibreSubgroup
open OAI.NumberTheory.RankCircuits.XL Reef

variable (w : (Tilt.Record.panel p d π E S hp hG hb K).Witness i x) (z : Fin 2 → Cycle E p) (hz : classes E p z = w.pair)

theorem minimal_admits {A : Type} [CommGroup A] {f : North.GQ →* A}
    (hf : IsLocallyConstant f) {m : ℕ} (hm : Admits f m) :
    Admits f (kwConductor (IntermediateField.fixedField f.ker)) := by
  apply (admits_iff_field hf).mpr
  exact Nat.sInf_mem (s := {n : ℕ | 0 < n ∧
    IntermediateField.fixedField f.ker ≤ cyclotomicSubfield n})
    ⟨m,(admits_iff_field hf).mp hm⟩

theorem admits_support {A : Type} [CommGroup A] {f : North.GQ →* A}
    {m : ℕ} (hm : Admits f m) {q : Nat.Primes} (hr : MarkedData.ramified q f) :
    q.val ∣ m := by
  obtain ⟨pos,ker⟩ := hm
  obtain ⟨g,hg,ne⟩ := hr
  by_contra h
  have he : q.val ∉ m.primeFactors := fun z => h (Nat.dvd_of_mem_primeFactors z)
  rw [← ker_cyclModMap_eq_fixingSubgroup pos] at ker
  exact ne (MonoidHom.mem_ker.mp (ker (MonoidHom.mem_ker.mpr
    (cyclModMap_loc_inertia_eq_one_of_not_mem _ he hg))))

local notation "N₄" => kwConductor (IntermediateField.fixedField (MonoidHom.ker (ξ₃)))


include hz in
theorem old_support (q : Nat.Primes) (hq : q ∉ ({p} ∪ S : PrimeSet)) (hd : ¬ q.val ∣ (N₄)) :
    ∀ j, UnramClass E p q (z j) := by
  have un : ¬ MarkedData.ramified q (ξ₃) := fun h =>
    hd (admits_support (minimal_admits ((R₃).prior_lc i)
      (prior_admits p d π E S hp hG hb K x i)) h)
  intro j
  apply (restrictAt_unramified E p q (z j)).mp
  change restrictAt E p q (classes E p z j) ∈ unramifiedAt E p q
  rw [hz]
  exact old_unramified (R₃) i E hp _ (w.old j) q (fun b => hq (hb q b)) un

open NumberField OAI.NumberTheory.RankCircuits
include hz in
theorem witness_bound (n : ℕ) (L : IntermediateField ℚ QB)
    [NumberField L] (hl : L ≤ fieldOf E p (ECPoints.Curve.Record.level p n) z) :
    let D := ECPoints.Curve.Record.levelD E p n 2
    (N₄) ∣ (N₃) ∧ Discriminant.radical ({p} ∪ S : PrimeSet) L ∣ (N₄) ∧
      (discr L).natAbs ≤ (D.factorial * ∏ r ∈ ({p} ∪ S : PrimeSet), r.val) ^ D *
        (Discriminant.radical ({p} ∪ S : PrimeSet) L) ^ D := by
  refine ⟨prior_divides p d π E S hp hG hb K x i,?_⟩
  have hr : ∀ q ∉ ({p} ∪ S : PrimeSet), ∀ g ∈ inertia q, residual E p (North.loc q g) = 1 := by
    intro q hq g hg
    have well : ¬ MarkedData.bad E p q := fun b => hq (hb q b)
    exact ECPoints.Curve.Record.residual_unram E p q (fun e => well (.inl e))
      (by_contra fun h => well (.inr h)) hg
  simpa only [Fintype.card_fin] using level_support E p z n ({p} ∪ S : PrimeSet) (mem_union_left _ (mem_singleton_self _))
    hr (N₄) (old_support p d π E S hp hG hb K x i w z hz) L hl

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Trial

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Trial.minimal_admits
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Trial.admits_support
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Trial.old_support
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Trial.witness_bound
