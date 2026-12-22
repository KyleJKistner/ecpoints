import Bridge.PowerCellInputs
import Bridge.PowerPairTrial

/-!
# A prefix charge divides the product of the two observed conductors

Every selected prime of the new tuple is recovered in the second marked extension,
including coordinates whose generator has changed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7100

namespace ECPoints.Exclusion.Pair
open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning Tame Filter Topology
open ECPoints.PowerLocal.Box
open OAI.NumberTheory.RankCircuits.XL North
open scoped Classical

variable {G : Type} [CommGroup G] [Fintype G] {I : Type}
  {S : PrimeSet} {X Y : ℝ} {p : Nat.Primes} {n : ℕ}


open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open ECPoints.Global.NorthBridge
open FrobeniusAverage
namespace Sites

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
    (ℓ : G →* Multiplicative (ZMod (p.val^(k+1)))) (B : PrimeSet) (move : ℕ → Prop)

variable (T : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (a b : ↥(MarkedSpace G X))
local notation "m₀" => markedCoordinates p hp hG a
local notation "m₁" => markedCoordinates p hp hG b
local notation "x₀" => reduced T (m₀)
local notation "x₁" => reduced T (m₁)
local notation "B₀" => retained E p (x₀)

local notation "C₀" => code E p k ℓ (B₀) move
local notation "L₀" => label (C₀) X (x₀)


variable (ready : BoxReady X (reduced T (markedCoordinates p hp hG a)))
    (i : ↥(occupied X (reduced T (markedCoordinates p hp hG a))))
local notation "q₀" => occupant X (x₀) i
local notation "g₀" => Split.value (x₀) (q₀)
local notation "S₀" => (Union.union (Singleton.singleton p) T : PrimeSet)
local notation "Z₀" => tameReading p k ℓ (B₀) (observed p T hp hG a i)


variable (c : tuple E p k ℓ move T hp hG a)

local notation "y₀" => (sampleEquiv X (x₀) (L₀) ready.large ready.simple ready.budget) c
local notation "b₀" => Subtype.val ((redrawEquiv E p k ℓ move T hp hG a ready) c)
local notation "r₀" => reduced T (markedCoordinates p hp hG (b₀))


include ready

theorem read_redraw :
    (c i).val.1 ∈ Split.support (r₀) ∧ Split.value (r₀) (c i).val.1 = (c i).val.2 := by
  let P : ∀ Y : ℝ, Sample G (S₀) Y → Prop :=
    fun _ x => (c i).val.1 ∈ Split.support x ∧ Split.value x (c i).val.1 = (c i).val.2
  change P _ (reduced T (markedCoordinates p hp hG
    (liftDraw (C₀) T hp hG a (remembers E p k ℓ (B₀) move) ready.simple (y₀))))
  rw [recover,test_reinsert T (m₀) (y₀).val P]
  let D := ofSample X (x₀) (L₀) ready.large ready.simple ready.budget
  change D.pick c i ∈ Split.support (D.build c) ∧
    Split.value (D.build c) (D.pick c i) = D.mark c i
  exact ⟨(congrArg (fun s : PrimeSet => D.pick c i ∈ s) (D.support_build c)).mpr
    (D.pick_mem c i),D.value_pick c i⟩

theorem redraw_divides : (c i).val.1.val ∣ kwConductor (ECPoints.Statement.fixedField (b₀).val) :=
  support_divides p T hp hG (b₀) (read_redraw E p k ℓ move T hp hG a ready i c).1

def selected (s : Finset ↥(occupied X (x₀))) : PrimeSet :=
  s.image fun u => (c u).val.1

theorem selected_divides (s : Finset ↥(occupied X (x₀))) :
    ∀ v ∈ selected E p k ℓ move T hp hG a c s,
      v.val ∣ kwConductor (ECPoints.Statement.fixedField (b₀).val) := by
  intro v hv
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hv
  exact redraw_divides E p k ℓ move T hp hG a ready u c

theorem charge_selected (s : Finset ↥(occupied X (x₀))) :
    charge a (selected E p k ℓ move T hp hG a c s) ∣
      kwConductor (ECPoints.Statement.fixedField a.val) *
      kwConductor (ECPoints.Statement.fixedField (b₀).val) :=
  charge_dvd a (b₀) _ (selected_divides E p k ℓ move T hp hG a ready c s)

end Sites
end ECPoints.Exclusion.Pair

#print axioms ECPoints.Exclusion.Pair.Sites.read_redraw
#print axioms ECPoints.Exclusion.Pair.Sites.charge_selected
