import Bridge.PowerMarkedConductor
import Bridge.PowerReplacementConductorWeights
import Bridge.PowerResampleFrequency

/-!
# Conductor bands and the actual observed marks

A finite family of references may overlap. Its entries can use
different band counts, support levels and bounds on the tame part.
Each retained atom is charged only for its positive excess over the
prescribed model mass. The denominator is the full marked space.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 130000

namespace ECPoints.Conductor.Primitive
open ECPoints.Statement ECPoints.Resample ECPoints.Global.RelativeVariety
open ECPoints.PowerLocal.Replacement ECPoints.PowerLocal
open ECPoints.Exclusion ECPoints.Global.NorthBridge
open Selmer.Support Filter HaarFinite
open scoped Classical

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
  (odd : 3 ≤ p.val) (hi : (Curve.residual E p).IsIrreducible)
  {G : Type} [CommGroup G] [Fintype G] (hG : IsPGroup p.val G)
  (ℓ : G →* Multiplicative (ZMod (p.val^(k+1)))) (X : ℝ)
  {U : Type*} {good : ℕ → Prop} (F : BadFields U good) (T : ℝ → ℕ)

structure BandFamily where
  ι : Type
  [finite : Fintype ι]
  m : ι → ℕ
  J : ∀ i, ConductorBands E (m i) ℓ
  a : ι → ℕ
  Y : ι → ℝ
  y : ∀ i, Tame.Coordinates p (a i) G (Y i)
  w : ι → ℚ
  pos : ∀ i, 0 ≤ w i
  keep : ι → ↥(MarkedSpace G X) → Prop

attribute [instance] BandFamily.finite

namespace BandFamily
variable {E p k ℓ X} (A : BandFamily E p k ℓ X)

def sectionAt (i : A.ι) := (A.J i).model (A.y i) odd

abbrev Key := Σ c : Σ i, (A.sectionAt odd i).A.Core,
  (A.sectionAt odd c.1).A.Values (A.sectionAt odd c.1).I c.2

def model := RankStratum.joint F (T X) A.w A.pos (A.sectionAt odd)

def records (z : A.Key odd) (φ : ↥(MarkedSpace G X)) :=
  A.keep z.1.1 φ ∧
    (A.J z.1.1).Observed (A.y z.1.1) odd hG z.1.2 z.2 φ

def atMass (z : A.Key odd) : ℚ :=
  (Nat.card {φ : ↥(MarkedSpace G X) // A.records odd hG z φ} : ℚ) / Nat.card ↥(MarkedSpace G X)

def budget (z : A.Key odd) : ℚ :=
  A.w z.1.1 * (A.sectionAt odd z.1.1).A.markedWeight
    (A.sectionAt odd z.1.1).I ⟨z.1.2,z.2⟩

def total : ℚ := ∑ i, A.w i * (A.sectionAt odd i).weight

def missed (φ : ↥(MarkedSpace G X)) : Prop :=
  ¬∃ i, A.keep i φ ∧ (A.J i).Available (A.y i) odd hG φ

def overrun := ∑ z : A.Key odd, max (A.atMass odd hG z - A.budget odd z) 0

theorem missed_iff (φ : ↥(MarkedSpace G X)) :
    Cover.missed (A.records odd hG) φ ↔ A.missed odd hG φ := by
  unfold Cover.missed missed
  apply not_congr
  constructor
  · rintro ⟨⟨⟨i,c⟩,z⟩,hk,ho⟩
    refine ⟨i,hk,((A.J i).available_iff (A.y i) odd hG φ).mpr ⟨⟨c,z⟩,ho,?_⟩⟩
    exact fun _ hx => (A.J i).unique (A.y i) odd hG φ hx ho
  · rintro ⟨i,hk,ha⟩
    exact ⟨⟨⟨i,ha.table.1⟩,ha.table.2⟩,hk,ha.observed⟩

theorem weight (z : A.Key odd) :
    (A.model odd F T).weight z = A.budget odd z := by
  change (A.w z.1.1 * (A.sectionAt odd z.1.1).A.coreWeight z.1.2 /
    Fintype.card ((A.sectionAt odd z.1.1).A.Values (A.sectionAt odd z.1.1).I z.1.2)) = _
  rw [mul_div_assoc]
  rfl

theorem atMass_le (z : A.Key odd) :
    A.atMass odd hG z ≤ (A.J z.1.1).atMass (A.y z.1.1) odd hG X z.1.2 z.2 := by
  let : Finite ↥(MarkedSpace G X) :=
    (markedSpace_finite (Patching.marked_kw p odd hG) X).to_subtype
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  exact Nat.card_le_card_of_injective (fun x => ⟨x.val,x.property.2⟩)
    (fun x y h => Subtype.ext (congrArg (fun u : {φ : ↥(MarkedSpace G X) //
      (A.J z.1.1).Observed (A.y z.1.1) odd hG z.1.2 z.2 φ} => u.val) h))

theorem atMass_eq [Fintype ↥(MarkedSpace G X)] (z : A.Key odd) :
    mass (unitMass (MarkedSpace G X)) (A.records odd hG z) = A.atMass odd hG z := by
  unfold mass unitMass atMass
  simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]

theorem excess_eq [Fintype ↥(MarkedSpace G X)] :
    (A.model odd F T).excess (unitMass (MarkedSpace G X)) (A.records odd hG) =
      A.overrun odd hG := by
  apply Finset.sum_congr rfl
  intro z _
  exact congrArg (fun a : ℚ => max a 0) (congrArg₂ (fun a b : ℚ => a-b)
    (A.atMass_eq odd hG z) (A.weight odd F T z))

include hi in
theorem retained {z : A.Key odd} {φ : ↥(MarkedSpace G X)}
    (hz : A.records odd hG z φ) (hr : ¬exception F T X φ.val) :
    (A.model odd F T).retain z.1 ∧
    rankOfMark E p k ℓ φ.val ≤ (A.model odd F T).height z.1 z.2 := by
  refine ⟨?_,(site_rank E p k odd hi ℓ F (T X) (A.sectionAt odd z.1.1)
    z.1.2 z.2 φ.val hz.2.site_match).le⟩
  rintro ⟨_,u,hu,ht,hd⟩
  exact hr ⟨u,hu,ht,hd.trans hz.2.completed⟩

end BandFamily
end ECPoints.Conductor.Primitive

#print axioms ECPoints.Conductor.Primitive.BandFamily.missed_iff
#print axioms ECPoints.Conductor.Primitive.BandFamily.excess_eq
#print axioms ECPoints.Conductor.Primitive.BandFamily.retained
