import Bridge.PowerReplacementSilentBuild
import Bridge.PowerReplacementSilentReference

/-!
# The actual draw and its supporting marked reference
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

local notation "J₁" => bands E ℓ T X t A hG hb expected
local notation "P₁" => pivot E ℓ T X t A hG hb expected info

variable {a : ℕ} (y : Tame.Coordinates p a G X) (odd : 3 ≤ p.val)

def original : (P₁).Draw y odd :=
  ((fun i => ⟨prime E ℓ T X t i,(((J₁).lift y odd).eligible_iff i _).mpr
      ⟨belongs E ℓ T X t i,wide E ℓ T X t i,divides E ℓ T X t i⟩⟩,
    fun i => ⟨generator E ℓ T X t i,rfl⟩),
   pair E ℓ T X t A hG hb expected info)

local notation "x₁" => original E ℓ T X t A hG hb expected info y odd

theorem used_mem (q : Nat.Primes) :
    q ∈ (P₁).used y odd (x₁) ↔
      q = Box.occupant X t A.first ∨ q ∈ Set.range (prime E ℓ T X t) :=
  (P₁).mem_used y odd (x₁) q

theorem present :
    (P₁).used y odd (x₁) ⊆ PowerLocal.Split.support t := by
  intro q hq
  rcases (used_mem E ℓ T X t A hG hb expected info y odd q).mp hq with rfl | ⟨i,rfl⟩
  · exact (Box.occupant_spec _ _ _).1
  · exact support E ℓ T X t i

theorem covered {q : Nat.Primes} (hq : q ∈ deleted E ℓ T X t A) :
    q ∉ ({p} ∪ T : PrimeSet) ∧ (q ∈ PowerLocal.Split.support t →
      q = Box.occupant X t A.first ∨ q ∈ Set.range (prime E ℓ T X t)) := by
  rcases Finset.mem_union.mp hq with h|h
  · have hu := (mem_region p T X A.first.val q).mp h
    exact ⟨hu.2,fun hs => .inl (Box.occupant_eq _ _ A.separate A.first hs hu.1).symm⟩
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
  have hu := (mem_region p T X ((f) i).val q).mp hi
  exact ⟨hu.2,fun hs => .inr ⟨i,Box.occupant_eq _ _ A.separate ((f) i) hs hu.1⟩⟩

theorem reference
    (agree : ∀ q ∉ ({p} ∪ T : PrimeSet), PowerLocal.Split.value y.2 q = PowerLocal.Split.value t q) :
    (P₁).Reference y odd (x₁) := by
  constructor
  · intro q hq hs
    have h := covered E ℓ T X t A (q := q) hq
    apply (used_mem E ℓ T X t A hG hb expected info y odd q).mpr
    apply h.2
    rw [← PowerLocal.Split.value_ne_one_iff,← agree q h.1]
    exact (PowerLocal.Split.value_ne_one_iff _ q).mpr hs
  · exact fun i => agree _ (PowerLocal.Split.outside _ (support E ℓ T X t i))
  · exact agree _ (PowerLocal.Split.outside _ (Box.occupant_spec _ _ A.first).1)

end Selection

end SilentBand
end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Selection.original
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Selection.reference
