import Bridge.ProcyclicTiltBandsSupply
import Bridge.PowerReplacementSilentInterval

/-!
# The chosen coordinates and their compatible alternatives have the required inertia
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Exclusion.Pair.Sites
open Filter Finset
open scoped Topology Classical



open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning Tame
open ECPoints.PowerLocal.Box
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open ECPoints.Global.NorthBridge
attribute [local instance] isGalois_fixedField
set_option synthInstance.maxHeartbeats 180000

variable {G : Type} [CommGroup G] [Fintype G]
  {T : PrimeSet} {X : ℝ} {p : Nat.Primes} {k n : ℕ}

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
    (ℓ : G →* Multiplicative (ZMod (p.val^(k+1)))) (move : ℕ → Prop)
    (T : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (a b : ↥(MarkedSpace G X)) (C : Subgroup G)
local notation "r₀" => record E p k ℓ move T hp hG a
local notation "r₁" => record E p k ℓ move T hp hG b
local notation "x₀" => reduced T (markedCoordinates p hp hG a)
local notation "x₁" => reduced T (markedCoordinates p hp hG b)
local notation "I₀" => occupied X (x₀)
local notation "I₁" => occupied X (x₁)
local notation "B₀" => bands C (r₀)
local notation "B₁" => bands C (r₁)

open FrobeniusAverage ECPoints.PowerLocal.Replacement
open ConductorBands.SilentBand
variable (m : ℕ) (h : m ≤ (bands C (record E p k ℓ move T hp hG a)).card) (i : Fin m)
local notation "j₀" => slots E p k ℓ move T hp hG a C m h i
local notation "g₀" => Split.value (x₀) (occupant X (x₀) (j₀))
local notation "T₀" => retained E p (x₀)
local notation "z₀" => tameReading p k ℓ (T₀) (observed p T hp hG a (j₀))

theorem choices_match
    {q : Nat.Primes} {g : G} (alt : (q,g) ∈ options E p k ℓ move T hp hG a (j₀)) :
    Subgroup.zpowers g = C ∧ MarkedData.width E p q = 0 ∧
      tameReading p k ℓ (T₀) (q,g) = (z₀) := by
  have old := slots_pivot E p k ℓ move T hp hG a C m h i
  have he := (mem_intervalPairs.mp alt).2.2
  have p₁ := Prod.mk.inj he
  have p₂ := Prod.mk.inj p₁.2
  exact ⟨p₁.1.trans old.2,p₂.1.trans old.1,(Prod.mk.inj p₂.2).1⟩

theorem choices_eq (ready : BoxReady X (x₀)) (active : move (j₀).val) :
    options E p k ℓ move T hp hG a (j₀) =
      Marking.slot E p k ℓ C (T₀) (z₀) ({p} ∪ T)
        (Intervals.a X (j₀).val) (Intervals.b X (j₀).val) := by
  have old := slots_pivot E p k ℓ move T hp hG a C m h i
  rw [options_eq E p k ℓ move T hp hG a ready (j₀) active old.1,old.2]

theorem slots_type (hc : C ∈ cyclicSubgroups G) (hn : Nat.card C = p.val^(n+1))
    (full : C.map ℓ = ⊤) : InertiaType ℓ (Subgroup.zpowers (g₀)) n k := by
  rw [(slots_pivot E p k ℓ move T hp hG a C m h i).2]
  exact of_full hc hn full

variable (hm : m+1 ≤ (bands C (record E p k ℓ move T hp hG a)).card)

theorem used_pivot (i : Fin m) : PivotSite E p C X (x₀) (used C (r₀) m hm i) :=
  slots_pivot E p k ℓ move T hp hG a C (m+1) hm i.castSucc

theorem spare_pivot : PivotSite E p C X (x₀) (spare C (r₀) m hm) :=
  slots_pivot E p k ℓ move T hp hG a C (m+1) hm (Fin.last m)

theorem different_primes (large : 1 < X) (i : Fin m) :
    occupant X (x₀) (used C (r₀) m hm i) ≠ occupant X (x₀) (spare C (r₀) m hm) :=
  fun e => spare_distinct C (r₀) m hm i (Box.occupant_injective X (x₀) large e)

end ECPoints.Exclusion.Pair.Sites

#print axioms ECPoints.Exclusion.Pair.Sites.choices_match
#print axioms ECPoints.Exclusion.Pair.Sites.choices_eq
#print axioms ECPoints.Exclusion.Pair.Sites.slots_type
#print axioms ECPoints.Exclusion.Pair.Sites.used_pivot
#print axioms ECPoints.Exclusion.Pair.Sites.spare_pivot
#print axioms ECPoints.Exclusion.Pair.Sites.different_primes
