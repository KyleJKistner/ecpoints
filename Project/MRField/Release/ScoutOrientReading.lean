import MRField.Release.ScoutOrientWeight
import MRField.Release.ScoutMarkPair

/-!
# Local terms for arbitrary geometric markings

Use the supplied, possibly rotated character on inertia. The second
factor is read at arithmetic Frobenius. Both conventions produce the
same invariant and the weighted reading fits the existing pair lemma.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2250000
set_option maxRecDepth 6800
namespace MRScout.Orient
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.CFT
open ECPoints.Global ECPoints.Global.Procyclic ECPoints.Global.LocalCyclic ECPoints.Global.Cyclic
open Selmer Selmer.Primitive Selmer.Bar Selmer.ScalarRealization Function Filter Topology
open Multiplicative
open scoped Classical
variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L] {p ℓ : ℕ}
    [Fact p.Prime] [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)
local notation "G" => localGal K ι
local notation "π" => resK K ι
local notation "R" => resCard K ι
local notation "Q" => Qpbar ℓ
local notation "V" => finPlace K ι
local notation "χ" => MonoidHom.comp (tateLine K p) (resK K ι)
local notation "C" => completionConditions (K := K) (p := p) ι
variable {n j : ℕ} [NeZero n]

def RawReads (y : GK K →* Multiplicative (ZMod p))
    (w : cycles χ (𝓝)) (r value : ZMod p) : Prop :=
  ∃ (a z : G → ZMod p) (t : G),
    (∀ g h, a (g*h) = a g + a h) ∧
    (∀ g : G, g.val ∈ Arith.Local.inertia ℓ → a g = r*(y (π g)).toAdd) ∧
    LC₁ (𝓝) z ∧ s1 χ z = 0 ∧ (∀ g : G, g.val ∈ Arith.Local.inertia ℓ → z g = 0) ∧
    IsGeoFrob t.val R ∧ z t⁻¹ = value ∧
    (∀ g h, w.val g h = a g * (tateLine K p (π g) * z h))

variable {ι} {ζ : L} {hζ : IsPrimitiveRoot ζ n} {i : K →+* L} {σ : GK L}
    {s : Single K p n ι} {b : (ZMod n)ˣ}
namespace Marking
variable (m : Marking ι s hζ i σ b)
variable {y : GK K →* Multiplicative (ZMod p)} {hy : LC₁ (𝓝) y}
    (match_y : Match (galCharacter y hy) (s.factor ^ (n/p)))
variable {r value : ZMod p} {w : cycles ((tateLine K p).comp (resK K ι)) (𝓝)}
include match_y

theorem direct (h : RawReads ι y w r value) :
    Mark.Reads ι m.data w (r * -(b.val.val : ZMod p)) value := by
  obtain ⟨a,z,t,ca,hi,lz,cz,iz,geo,ev,cup⟩ := h
  refine ⟨a,z,t,ca,?_,lz,cz,iz,geo,ev,cup⟩
  intro g hg
  rw [hi g hg,m.scale match_y,mul_assoc]

theorem weighted (h : RawReads ι y w r value) :
    Mark.Reads ι m.data w r (-(b.val.val : ZMod p)*value) :=
  shift (unit_mul s.multiple b) (m.direct match_y h)

include m in
theorem sign (odd : 2 < p) (h : RawReads ι y w r value) :
    invariant ι C odd ((C).cls w) = r * (b.val.val : ZMod p) * value := by
  rw [Mark.reading ι odd m.data w _ _ (m.direct match_y h)]
  ring

include m in
theorem term {z : GK K → GK K → qbarˣ} (eq : UnitLocal.compares ι z w.val)
    (h : RawReads ι y w r value) :
    AnyPlace.term ι z r (-(b.val.val : ZMod p)*value) :=
  ⟨m.data,w,eq,m.weighted match_y h⟩

end Marking
end MRScout.Orient
#print axioms MRScout.Orient.Marking.direct
#print axioms MRScout.Orient.Marking.weighted
#print axioms MRScout.Orient.Marking.sign
#print axioms MRScout.Orient.Marking.term

