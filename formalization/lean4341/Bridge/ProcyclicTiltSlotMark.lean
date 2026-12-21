import Bridge.ProcyclicTiltSlotAssembly

/-!
# Surjectivity persists for every replacement, before any probability estimate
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


local notation "φ₄" => assembled p d π E S K b

omit [Fintype ↥(MarkedSpace G X)] in
theorem part_mem (i : Fin K.m) (g : North.GQ) : (F₃) i (b i) g ∈ K.C i := by
  rw [← (V₀ i (b i)).2.2.2.2.2.1]
  obtain ⟨a,e⟩ := (D₀).spans (b i).val.1 (North.cycl₁ (b i).val.1 g)
  rw [Slot.factor,Replacement.Orientation.factor,MonoidHom.comp_apply,← e,map_zpow,
    Replacement.Orientation.direct_apply]
  exact Subgroup.zpow_mem_zpowers _ _

include ready in
theorem available (i : Fin K.m) : K.C i ≤ (φ₄).range := by
  rw [← (V₀ i (b i)).2.2.2.2.2.1]
  exact Subgroup.zpowers_le_of_mem ⟨North.loc _ (lift _),
    read_assembled p d π E S hp hG hb K x ready b i⟩

include ready in
theorem past_available (g : North.GQ) : K.seed g ∈ (φ₄).range := by
  have t : (φ₄) g ∈ (φ₄).range := ⟨g,rfl⟩
  have u : (∏ i, (F₃) i (b i) g) ∈ (φ₄).range := Subgroup.prod_mem _ fun i _ =>
    available p d π E S hp hG hb K x ready b i (part_mem p d π E S K b i g)
  have r := (φ₄).range.div_mem t u
  rwa [assembled,MonoidHom.mul_apply,MonoidHom.finsetProd_apply,mul_div_cancel_right] at r

include ready in
theorem onto : Function.Surjective (φ₄) := by
  intro u
  obtain ⟨g,rfl⟩ := x.val.val.property.2 u
  change x.val.val.val g ∈ (φ₄).range
  rw [← total_eq p d π E S hp hG hb K x,MonoidHom.mul_apply,MonoidHom.finsetProd_apply]
  exact (φ₄).range.mul_mem (past_available p d π E S hp hG hb K x ready b g)
    (Subgroup.prod_mem _ fun i _ => available p d π E S hp hG hb K x ready b i
      (part_mem p d π E S K (a₃) i g))

def redraw : ↥(MarkedSpace G X) :=
  let f : Characters G X := ⟨(φ₄),constant p d π E S hp hG hb K x b,_,
    admissible p d π E S hp hG hb K x b, fits p d π E S hp hG hb K x ready b⟩
  let a := (⟨f,onto p d π E S hp hG hb K x ready b⟩ : {f : Characters G X // Tame.onto f})
  ⟨markOnto a,markOnto_mem a⟩

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.part_mem
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.available
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.past_available
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.onto
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.redraw
