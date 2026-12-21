import Bridge.ProcyclicTiltSlotPairs

/-!
# A marked draw in a record fibre gives an eligible assignment
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot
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
local notation "D₂" => Tilt.Record.block p d π E S hp hG hb (X := X) K
local notation "H₂" => Tilt.Record.panel p d π E S hp hG hb (X := X) K

variable (x : ↥(Tilt.Record.block p d π E S hp hG hb (X := X) K))
local notation "R₃" => Tree.Ordered.schedule (H₂) x
local notation "N₃" => kwConductor (fixedField x.val.val)
local notation "r₃" => reduced S (markedCoordinates p hp hG x.val)
local notation "P₃" => Schedule.place (R₃)

include hG in
theorem image_read (φ : MarkedExt G) (q : Nat.Primes) (hq : q ≠ p) :
    inertiaType φ q = Subgroup.zpowers (Tame.read φ.val q) := by
  change Marked.inertiaImage (galEquiv φ) q = _
  rw [marked_inertiaImage_eq]
  exact inertia_eq_zpowers_read p q hq hG _ (marked_lc φ)

theorem position (i : Fin K.m) :
    (P₃) i ∉ ({p} ∪ S : PrimeSet) ∧
    Subgroup.zpowers (Tame.read x.val.val.val ((P₃) i)) = K.C i ∧
    Tame.read x.val.val.val ((P₃) i) ≠ 1 := by
  have h : (P₃) i ∈ Site.selected p d π E S hp hG x.val := by
    rw [← mem_coe,← (draw p d π E S hp hG hb K x).sweep]
    exact ⟨i,rfl⟩
  have out := ((Site.mem_selected p d π E S hp hG hb x.val _).mp h).1
  have ne : (P₃) i ≠ p := fun e => out (mem_union_left _ (mem_singleton.mpr e))
  have eq := (image_read p hG x.val.val _ ne).symm.trans
    ((draw p d π E S hp hG hb K x).tags i)
  refine ⟨out,eq,fun hz => ?_⟩
  have hn := ((Margin.mem_active π).mp (Trial.slot_active p d π E S hp hG hb K x i)).2
  exact hn (by rw [← eq,hz,Subgroup.zpowers_one_eq_bot,Subgroup.map_bot])

theorem covers (i : Fin K.m) : (P₃) i ∈ Split.support (r₃) := by
  obtain ⟨out,_,ne⟩ := position p d π E S hp hG hb K x i
  exact (Split.value_ne_one_iff (r₃) _).mp
    ((reads_marked p S hp hG x.val).value _ out ▸ ne)

theorem listed (i : Fin K.m) :
    ((P₃) i,Tame.read x.val.val.val ((P₃) i)) ∈ choices p d π E S X K i := by
  obtain ⟨out,eq,ne⟩ := position p d π E S hp hG hb K x i
  have no : (P₃) i ≠ p := fun e => out (mem_union_left _ (mem_singleton.mpr e))
  have ok := read_tame p _ no hG _ (marked_lc x.val.val)
  refine (eligibility p d π E S X K i).mpr
    ⟨((draw p d π E S hp hG hb K x).slot i).2,out,ne,ok,
      ((H₂).valid x).narrow i,eq,ok,?_⟩
  obtain ⟨u,hu⟩ := x
  have e : readKey p d π E S hp hG hb u = K := (mem_filter.mp hu).2
  subst K
  intro v
  rfl

def assignment : Assignment p d π E S X K :=
  fun i => ⟨_,listed p d π E S hp hG hb K x i⟩

local notation "a₃" => assignment p d π E S hp hG hb K x
local notation "F₃" => Slot.factor p d π E S X K

theorem part_eq (i : Fin K.m) :
    (R₃).factor i = π.comp ((F₃) i ((a₃) i)) := by
  obtain ⟨u,hu⟩ := x
  have e : readKey p d π E S hp hG hb u = K := (mem_filter.mp hu).2
  subst K
  rfl

theorem total_eq : K.seed * ∏ i, (F₃) i ((a₃) i) = x.val.val.val := by
  obtain ⟨u,hu⟩ := x
  have e : readKey p d π E S hp hG hb u = K := (mem_filter.mp hu).2
  subst K
  exact ((slots p d π E S hp hG hb u).assemble hG u.val).symm

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.image_read
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.position
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.covers
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.listed
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.part_eq
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.total_eq
