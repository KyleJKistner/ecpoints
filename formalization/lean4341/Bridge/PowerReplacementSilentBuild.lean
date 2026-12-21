import Bridge.PowerReplacementSilentSequence

/-!
# A conductor array and its first silent interval

The chosen interval indices, their full inertia types and the silent
position all come from the reference sample. The rational expected
prime counts are arbitrary inputs to the later interval tests.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 130000
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix Selmer Filter
open scoped MatrixGroups Matrix Classical Topology
namespace ECPoints.PowerLocal.Replacement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Global.NorthBridge
open MarkedData Module NumberField
variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {d m : ℕ}
open Positions Selmer.Support
open Assignment (Inputs)
open ECPoints.Conductor ECPoints.Conductor.HaarFinite
open ECPoints.Statement
attribute [local instance] isGalois_fixedField
variable {G : Type} [CommGroup G] {ℓ : G →* Sampling.Cyclic p (d+1)}

namespace ConductorBands
variable {J : ConductorBands E m ℓ}
namespace SilentBand

namespace Selection
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] {p : Nat.Primes} {d : ℕ}
  [Fintype G] (ℓ : G →* Sampling.Cyclic p (d+1))
  (T : PrimeSet) (X : ℝ) {Y : ℝ} (t : Tame.Sample G ({p} ∪ T) Y)

local notation "Occ" => Box.occupied X t

variable {C : Subgroup G} (A : Box.Silent X t (width E p) C)
  (hG : IsPGroup p.val G) (hb : ∀ r, bad E p r → r ∈ ({p} ∪ T : PrimeSet))
  (expected : ℕ → ℚ) {n : ℕ} (info : InertiaType ℓ C n d)

local notation "Idx" => Indices E ℓ T X t
local notation "f" => index E ℓ T X t
local notation "g" => group E ℓ T X t

def deleted : PrimeSet :=
  region p T X A.first.val ∪ Finset.univ.biUnion (fun i : Idx => region p T X ((f) i).val)

def bands (hG : IsPGroup p.val G) (hb : ∀ r, bad E p r → r ∈ ({p} ∪ T : PrimeSet))
    (expected : ℕ → ℚ) : ConductorBands E (size E ℓ T X t) ℓ where
  T := deleted E ℓ T X t A
  band i := rawBand p T X ((f) i).val (expected ((f) i).val)
  sub := g
  h i := height p ((g) i)
  n i := Pivot.degree p d ℓ ((g) i) - 1
  info i := of_projected hG _ (active E ℓ T X t i)
  good _ _ hq := region_good T hb hq
  nn _ _ _ := zero_le_one
  positive i := by
    apply raw_positive T hb (belongs E ℓ T X t i) (wide E ℓ T X t i)
    have hi : Nat.card ((g) i) = p.val^(height p ((g) i)+1) :=
      (of_projected hG _ (active E ℓ T X t i)).order
    rw [← hi]
    exact divides E ℓ T X t i
  disjoint i j ne :=
    region_disjoint p T X A.large (index_mem E ℓ T X t i) (index_mem E ℓ T X t j)
      (fun h => ne ((index_strict E ℓ T X t).injective (Subtype.ext h)))
  inside i _ hq := Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,hq⟩)

local notation "J₁" => bands E ℓ T X t A hG hb expected

def pivot (info : InertiaType ℓ C n d) : (bands E ℓ T X t A hG hb expected).SilentBand where
  slots := region p T X A.first.val
  sub := C
  h := n
  info := info
  inside _ hq := Finset.mem_union_left _ hq
  good _ hq := region_good T hb hq
  separate i := region_disjoint p T X A.large
    (Box.occupied_subset _ _ A.first.property) (index_mem E ℓ T X t i) (away E ℓ T X t i A)

local notation "P₁" => pivot E ℓ T X t A hG hb expected info

theorem counting {a : ℕ} {Z : ℝ} (y : Tame.Coordinates p a G Z) (odd : 3 ≤ p.val) :
    ((J₁).model y odd).A.Counting := fun _ _ _ => rfl

theorem first : (P₁).First A := mem_region p T X A.first.val

theorem silent_support :
    Box.occupant X t A.first ∈ PowerLocal.Split.support t := (Box.occupant_spec _ _ _).1

theorem silent_inside :
    Box.occupant X t A.first ∈ region p T X A.first.val :=
  (mem_region _ _ _ _ _).mpr ⟨(Box.occupant_spec _ _ _).2,
    PowerLocal.Split.outside _ (Box.occupant_spec _ _ _).1⟩

theorem silent_divides : Nat.card C ∣ (Box.occupant X t A.first).val - 1 := by
  have hs := (Box.occupant_spec X t A.first).1
  have hv := PowerLocal.Split.value_label t hs
  rw [Tame.labels,ite_eq_right (PowerLocal.Split.outside _ hs),tameInertiaElems,Finset.mem_filter] at hv
  have hd := hv.2.2
  rw [← Nat.card_zpowers, A.first_type.2] at hd
  exact hd

def pair : (P₁).Pair :=
  (⟨Box.occupant X t A.first, Finset.mem_filter.mpr
    ⟨silent_inside E T X t A, A.first_type.1, silent_divides E T X t A⟩⟩,
    ⟨PowerLocal.Split.value t (Box.occupant X t A.first),A.first_type.2⟩)

end Selection
end SilentBand
end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Selection.bands
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Selection.pivot
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Selection.pair
