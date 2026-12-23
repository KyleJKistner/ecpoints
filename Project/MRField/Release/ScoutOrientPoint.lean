import MRField.Release.ScoutOrientConj
import MRField.Release.ScoutOrientTrace

/-!
# A single pointing realizes the joint conjugation

Lift the sampling element through the whole quotient just once. The
underlying Hecke factor, base prime and unit power remain unchanged.
A single local geometric Frobenius then projects to the sampled conjugate.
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

def upstairs (K : IntermediateField ℚ ℂ) {L : IntermediateField ℚ ℂ}
    {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)
    (top : localGal L ι = ⊤) : localGal K ι →* GK L :=
  (resK L ι).comp (Subgroup.inclusion (show localGal K ι ≤ localGal L ι by
    rw [top]; exact le_top))

variable {ι} {ζ : L} {hζ : IsPrimitiveRoot ζ n} {i : K →+* L} {σ : GK L}
    {s : Single K p n ι} {b : (ZMod n)ˣ} {D : Type*} [Group D]

omit [NumberField K] [NumberField L] in
theorem restrict_upstairs (h : K ≤ L) (top : localGal L ι = ⊤) (g : G) :
    Subgroup.inclusion (GK_antitone h) (upstairs K ι top g) = π g := rfl

omit [NumberField K] [NumberField L] in
theorem upstairs_lc (top : localGal L ι = ⊤) (q : GK L →* D) (hq : LC₁ (𝓝) q) :
    LC₁ (𝓝) (q.comp (upstairs K ι top)) := by
  have e : Continuous (upstairs K ι top) :=
    (continuous_resK L ι).comp (continuous_subtype_val.subtype_mk _)
  exact fun g => (e.tendsto g).eventually (hq _)

omit [Fact p.Prime] in
theorem Marking.point (m : Marking ι s hζ i σ b) (h : K ≤ L) (top : localGal L ι = ⊤)
    (q : GK L →* D) {x : D} (hx : x ∈ q.range) :
    ∃ (κ : qbar →+* Qpbar ℓ) (s' : Single K p n κ) (τ : GK L)
      (full : localGal L κ = ⊤) (t : localGal K κ),
      finPlace K κ = V ∧ s'.factor = s.factor ∧ Marking κ s' hζ i τ b ∧
      IsGeoFrob t.val (resCard K κ) ∧ upstairs K κ full t = τ ∧ q τ = x⁻¹*q σ*x := by
  obtain ⟨u,rfl⟩ := hx
  let v := Subgroup.inclusion (GK_antitone h) u
  let κ := ι.comp (u : GQ).toRingHom
  have full : localGal L κ = ⊤ := (localGal_pre L ι u).trans top
  have m' := m.move h u
  obtain ⟨g,hg,eg⟩ := (isGeoFrobK_iff ..).mp m'.geo
  let t := Subgroup.inclusion (localGal_antitone κ h) g
  refine ⟨κ,s.move v,u⁻¹*σ*u,full,t,((finPlace_eq_iff ..).mpr (samePlace_pre ι v)).symm,
    rfl,m',?_,eg,?_⟩
  · rw [← m'.same]
    exact hg
  · rw [map_mul,map_mul,map_inv]

end MRScout.Orient
#print axioms MRScout.Orient.restrict_upstairs
#print axioms MRScout.Orient.upstairs_lc
#print axioms MRScout.Orient.Marking.point

