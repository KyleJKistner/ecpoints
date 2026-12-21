import Bridge.ProcyclicTiltSlotBudget
import Bridge.ProcyclicTiltSlotBands

/-!
# Reassemble the full character without changing the conductor cutoff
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
variable (ready : BoxReady X (reduced S (markedCoordinates p hp hG x.val)))
    (b : Assignment p d π E S X K)
local notation "V₀" => Slot.valid p d π E S X K
local notation "W₀" => draw p d π E S hp hG hb K x
local notation "N₄" => kwConductor (IntermediateField.fixedField K.seed.ker)

local notation "a₃" => assignment p d π E S hp hG hb K x
local notation "F₃" => Slot.factor p d π E S X K
local notation "D₀" => ECPoints.PowerLocal.Replacement.Orientation.conductor

def assembled : GQ →* G := K.seed * ∏ i, (F₃) i (b i)

local notation "φ₄" => assembled p d π E S K b

include hp hG in
theorem admits_multiple {f : GQ →* G} (lc : IsLocallyConstant f) {n : ℕ}
    (had : Admits f n) {m : ℕ} (hm : 0 < m)
    (hd : kwConductor (IntermediateField.fixedField f.ker) ∣ m) :
    Admits f m := by
  let f₀ : Characters G n := ⟨f,lc,n,had,le_rfl⟩
  obtain ⟨⟨w,u⟩,hu⟩ := (allEquiv p hp hG n).surjective f₀
  have he : combine w u = f := congrArg (fun y : Characters G n => y.val) hu
  rw [← he,exact_conductor] at hd
  rw [← he]
  exact (combine_admits w u hm).mpr hd

include x in
theorem constant : IsLocallyConstant (φ₄) := by
  refine (seed_lc p d π E S hp hG hb K x).mul ?_
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  have h : ∀ᶠ u in 𝓝 g, ∀ i, (F₃) i (b i) u = (F₃) i (b i) g :=
    eventually_all.mpr fun i => (IsLocallyConstant.iff_eventually_eq _).mp
      (factor_lc p d π E S X K i (b i)) g
  filter_upwards [h] with u hu
  simp only [MonoidHom.finsetProd_apply,hu]

include x in
theorem admissible : Admits (φ₄) ((N₄) * ∏ i, (b i).val.1.val) := by
  have lc := seed_lc p d π E S hp hG hb K x
  have ad := seed_admits p d π E S hp hG hb K x
  have pos := Nat.mul_pos (Trial.minimal_admits lc ad).1
    (prod_pos (s := univ) (fun i _ => (b i).val.1.property.pos))
  have ok := admits_multiple p hp hG lc ad pos (dvd_mul_right _ _)
  refine ⟨pos,fun g hg => ?_⟩
  rw [MonoidHom.mem_ker,assembled,MonoidHom.mul_apply,MonoidHom.mem_ker.mp (ok.2 hg),one_mul,
    MonoidHom.finsetProd_apply]
  apply prod_eq_one
  intro i _
  have hd : (b i).val.1.val ∣ (N₄) * ∏ j, (b j).val.1.val :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun j => (b j).val.1.val) (mem_univ i)) _
  rw [Slot.factor,Replacement.Orientation.factor,MonoidHom.comp_apply,CyclFix.prime _ hd hg,map_one]

include ready in
theorem read_assembled (i : Fin K.m) :
    Tame.read (φ₄) (b i).val.1 = (b i).val.2 := by
  have eq := fresh p d π E S hp hG hb K x ready b i
  unfold Tame.read at *
  rw [assembled,MonoidHom.mul_apply,eq,one_mul,MonoidHom.finsetProd_apply,
    prod_eq_single_of_mem i (mem_univ _)]
  · exact factor_read p d π E S X K i (b i)
  intro j _ ne
  exact factor_off p d π E S X K j (b j) _ (fun h => ne
    (injective p d π E S hp hG hb K x ready b h.symm)) _ (lift_mem _)

omit [Fintype ↥(MarkedSpace G X)] in
theorem read_other (q : Nat.Primes) (hq : q ∉ Set.range (fun i => (b i).val.1)) :
    Tame.read (φ₄) q = Tame.read K.seed q := by
  rw [Tame.read,Tame.read,assembled,MonoidHom.mul_apply,MonoidHom.finsetProd_apply,
    prod_eq_one,mul_one]
  exact fun j _ => factor_off p d π E S X K j (b j) q (fun h => hq ⟨j,h.symm⟩) _ (lift_mem _)

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.admits_multiple
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.constant
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.admissible
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.read_assembled
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.read_other
