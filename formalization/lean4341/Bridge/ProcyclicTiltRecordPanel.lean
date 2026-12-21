import Bridge.ProcyclicTiltRecordKey
import Bridge.ProcyclicTiltTreeLimit

/-!
# The original marked sample is partitioned by explicit conductor records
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

local notation "K₂" => readKey p d π E S hp hG hb

variable [Fintype ↥(MarkedSpace G X)] (K : Key G p d)

def block : Finset ↥(MarkedSpace G X) := univ.filter fun x => (K₂) x = K

local notation "D₂" => block p d π E S hp hG hb (X := X)

theorem block_eq (x : ↥((D₂) K)) : (K₂) x.val = K :=
  (mem_filter.mp x.property).2

def draw (x : ↥((D₂) K)) : Draw p d π E S hp hG x.val K :=
  recover p d π E S hp hG hb x.val (block_eq p d π E S hp hG hb K x)

def own : ↥((D₂) ((K₂) φ)) := ⟨φ,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

def panel : Tree.Ordered E p d K.m
    (fun x : ↥((D₂) K) => π.comp x.val.val.val) where
  schedule x := (draw p d π E S hp hG hb K x).schedule
  fixed := ↑K.fixed
  valid x := (draw p d π E S hp hG hb K x).valid
  seed x y := (draw p d π E S hp hG hb K x).past.trans (draw p d π E S hp hG hb K y).past.symm
  exterior x y q h :=
    (evaluates p d π E S hp hG _ (draw p d π E S hp hG hb K x) q h).trans
      (evaluates p d π E S hp hG _ (draw p d π E S hp hG hb K y) q h).symm

local notation "R₂" => panel p d π E S hp hG hb (X := X)

theorem prepared (good : ↥(MarkedSpace G X) → Prop)
    (tests : ((R₂) ((K₂) φ)).Tests π ((K₂) φ).C (fun x => good x.val)) :
    Tree.Prepared p d π E S hp hG (K₂) good φ :=
  ⟨_,(R₂) ((K₂) φ),((K₂) φ).C,
    fun x => (draw p d π E S hp hG hb _ x).sweep,
    fun x => (draw p d π E S hp hG hb _ x).tags,tests⟩

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record.block_eq
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record.draw
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record.panel
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record.prepared
