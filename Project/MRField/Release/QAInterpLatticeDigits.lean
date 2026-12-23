import MRField.Release.QACornerConditions
import MRField.Release.ScoutLatInstances

/-! The finite index attached to a sublattice L containing π^b U.
An n-digit reading in L uses n+b digits in U and kills the image of L at b. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace QAInterp.LatticeDigits
open MRField MRChecks.Power MRScout.Lattice
open scoped Classical
variable {p t b : ℕ} [Fact p.Prime] {U M : Type} [AddCommGroup U]
    [Module (Coeff.O p t) U] [AddCommGroup M] {D : AddMonoid.End M}
    (q : QACorner.Readings (Coeff.pi p t) U D) (L : Submodule (Coeff.O p t) U)
local notation "π" => Coeff.pi p t

def index (b : ℕ) : Index D b where
  H := L.toAddSubgroup.map (q.value b)
  stable := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨π • x,L.smul_mem _ hx,q.step _ _⟩
  killed := by
    rintro _ ⟨x,_,rfl⟩
    exact q.killed _ _

local notation "I" => index q L b
variable (inside : multiples (Coeff.pi p t) b U ≤ L)

def read (b n : ℕ) : L →+ (index q L b).space :=
  (index q L b).proj.comp ((q.value (n+b)).comp L.subtype.toAddMonoidHom)

theorem zero_iff (y : M) :
    (I).proj y = 0 ↔ ∃ x ∈ L, q.value b x = y :=
  QuotientAddGroup.eq_zero_iff y

include inside

theorem mem (x : U) : (I).proj (q.value b x) = 0 ↔ x ∈ L := by
  rw [zero_iff]
  constructor
  · rintro ⟨y,hy,ey⟩
    have h := inside ((q.congr b x y).mp ey.symm)
    exact (sub_add_cancel x y) ▸ L.add_mem h hy
  · exact fun h => ⟨x,h,rfl⟩

theorem kernel (n : ℕ) (x : L) (hx : read q L b n x = 0) :
    x ∈ multiples π n (↥L) := by
  obtain ⟨y,hy,ey⟩ := (zero_iff q L (b := b) (q.value (n+b) x.val)).mp hx
  have e : q.value (n+b) x.val = q.value (n+b) (π^n • y) := by
    rw [q.scale,Nat.add_comm n b,q.lower,Nat.add_comm b n]
    exact ey.symm
  obtain ⟨z,hz⟩ := (q.congr _ _ _).mp e
  refine ⟨⟨π^b • z+y,L.add_mem (inside ⟨z,rfl⟩) hy⟩,Subtype.ext ?_⟩
  change x.val = π^n • (π^b • z + y)
  rw [smul_add,← mul_smul,← pow_add,← hz,sub_add_cancel]

theorem onto (n : ℕ) (y : (I).space) (hy : ((I).operator^n) y = 0) :
    ∃ x : L, read q L b n x = y := by
  obtain ⟨v,rfl⟩ := (I).onto y
  have hz : (I).proj ((D^n) v) = 0 :=
    (powers _ (I).map_parameter n v).trans hy
  have h : (D^(n+b)) v = 0 := by
    rw [Nat.add_comm,pow_add,end_mul]
    exact (I).killed ((QuotientAddGroup.eq_zero_iff _).mp hz)
  obtain ⟨x,hx⟩ := q.onto (n+b) v h
  have xm : x ∈ L := by
    apply (mem q L inside x).mp
    rw [← q.lower b n x,Nat.add_comm b n,hx]
    exact hz
  exact ⟨⟨x,xm⟩,congrArg (I).proj hx⟩

def readings : QACorner.Readings π (↥L) (I).operator where
  value := read q L b
  zero x := by
    change (I).proj (q.value (0+b) x.val) = 0
    rw [zero_add]
    exact (mem q L inside x.val).mpr x.property
  step n x := congrArg (I).proj (q.step (n+b) x.val)
  down n x := by
    change (I).proj (D (q.value (n+1+b) x.val)) = (I).proj (q.value (n+b) x.val)
    rw [show n+1+b = n+b+1 by omega,q.down]
  kernel := kernel q L inside
  onto := onto q L inside

theorem complete (full : q.Complete) : (readings q L inside).Complete := by
  intro y y0 step
  have lower (n a : ℕ) : ((I).operator^a) (y (n+a)) = y n := by
    induction a with
    | zero => rw [pow_zero]; rfl
    | succ a ih => rw [pow_succ,end_mul,← Nat.add_assoc,step,ih]
  obtain ⟨x,hx⟩ := full ((I).restore ∘ y) (by rw [Function.comp_apply,y0,map_zero]) (by
    intro a
    exact ((I).scale.reverse _).symm.trans (congrArg (I).restore (step a)))
  have eq (n) : (I).proj (q.value (n+b) x) = y n := by
    rw [hx]
    exact ((I).scale.turn _).trans (lower n b)
  have xm : x ∈ L := by
    apply (mem q L inside x).mp
    simpa only [zero_add,y0] using eq 0
  exact ⟨⟨x,xm⟩,eq⟩

end QAInterp.LatticeDigits
#print axioms QAInterp.LatticeDigits.index
#print axioms QAInterp.LatticeDigits.mem
#print axioms QAInterp.LatticeDigits.kernel
#print axioms QAInterp.LatticeDigits.onto
#print axioms QAInterp.LatticeDigits.readings
#print axioms QAInterp.LatticeDigits.complete
