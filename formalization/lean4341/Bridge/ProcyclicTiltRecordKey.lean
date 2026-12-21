import Bridge.ProcyclicTiltRecordExterior

/-!
# A record on actual marked fields, retaining the complete unselected character
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record
open Filter Finset
open scoped Topology Classical


open ECPoints.PowerLocal ECPoints.PowerLocal.Replacement ECPoints.PowerLocal.Box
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
    {X : ℝ} (φ : ↥(MarkedSpace G X))

local notation "Q₂" => Site.selected p d π E S hp hG φ
local notation "J₂" => activeSites E p S hp hG d π φ
local notation "w₂" => Pivot.degree p d π ∘ inertiaType φ.val

local notation "L₂" => slots p d π E S hp hG hb φ

local notation "A₂" => arrange p d π E S hp hG hb φ

local notation "B₂" => retained p d π E S hp hG φ

/-- A fixed stratum. Each moving slot has its own retained-site readings.
The slot prime and generator themselves will be disclosed only in the prefix. -/
structure Key (G : Type) [CommGroup G] (p : Nat.Primes) (d : ℕ) where
  m : ℕ
  fixed : PrimeSet
  seed : GQ →* G
  band : Fin m → ℕ
  C : Fin m → Subgroup G
  labels : Fin m → ↥fixed → Sampling.Cyclic p (d+1)

def readKey : Key G p d where
  m := (Q₂).card
  fixed := (B₂)
  seed := (L₂).base hG φ.val
  band := intervalIndex p d π E S hp hG hb φ
  C := inertiaType φ.val ∘ (L₂).prime
  labels i q := (A₂).factor i (North.loc q.val (North.frob q.val))

local notation "K₂" => readKey p d π E S hp hG hb

/-- Recovery on the fibre of a single record. -/
structure Draw (K : Key G p d) where
  schedule : Schedule p d (π.comp φ.val.val) (Fin K.m)
  sweep : Set.range schedule.place = (↑(Q₂) : Set Nat.Primes)
  valid : schedule.Selection E (↑K.fixed)
  past : schedule.seed = π.comp K.seed
  tags : ∀ i, inertiaType φ.val (schedule.place i) = K.C i
  slot : ∀ i, K.band i ∈ Intervals.indices X ∧ Box.interval X (K.band i) (schedule.place i)
  seen : ∀ i (q : ↥K.fixed), schedule.factor i (North.loc q.val (North.frob q.val)) =
    K.labels i q

def present : Draw p d π E S hp hG φ ((K₂) φ) where
  schedule := (A₂)
  sweep := range_slots p d π E S hp hG hb φ
  valid := selection p d π E S hp hG hb φ
  past := rfl
  tags _ := rfl
  slot := interval_spec p d π E S hp hG hb φ
  seen _ _ := rfl

def recover {K : Key G p d} (h : (K₂) φ = K) : Draw p d π E S hp hG φ K :=
  h ▸ present p d π E S hp hG hb φ

variable {K : Key G p d} (z : Draw p d π E S hp hG φ K)

theorem evaluates (q : Nat.Primes) (hq : q ∈ K.fixed) :
    z.schedule.evaluation q = ∏ i, K.labels i ⟨q,hq⟩ :=
  prod_congr rfl fun i _ => z.seen i ⟨q,hq⟩

theorem position_level (i : Fin K.m) :
    z.schedule.degree i = Pivot.degree p d π (K.C i) :=
  Nat.pow_right_injective p.property.two_le
    ((z.schedule.size i).symm.trans (Pivot.size p d π (z.tags i)))

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record.readKey
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record.present
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record.recover
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record.evaluates
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record.position_level
