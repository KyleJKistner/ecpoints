import Bridge.PowerCellRetained

/-!
# Conditioning on a label set selected from the first draw

Compute the set B separately on every marked sample, then record the
labels at B. On a collision-free cell this gives the same fiber as using
the original B as a fixed parameter. This step is needed to apply a
two-copy bound with one partition for the entire sample.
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

theorem retained_eq (hn : noCollision X (x₀))
    (he : tag (code E p k ℓ B move) T hp hG b = tag (code E p k ℓ B move) T hp hG a) :
    retained E p (x₁) = (B₀) := by
  obtain ⟨y,hy,ey⟩ := (key_iff (code E p k ℓ B move) T (m₀) (m₁) hn).mp he
  have h := fixed E p k ℓ B move X (x₀) y hn ((recordData_iff _ X (x₀) y hn).mpr hy)
  rw [← ey]
  exact (test_reinsert T (m₀) y (fun _ r => retained E p r = (B₀))).mpr h

abbrev Entry (G : Type) [CommGroup G] (p : Nat.Primes) (k : ℕ) (B : PrimeSet) :=
  Subgroup G × ℕ × (↥B → Multiplicative (ZMod (p.val^(k+1)))) × Option (Nat.Primes × G)

abbrev Archive (G : Type) [CommGroup G] [Fintype G] (p : Nat.Primes)
    (k n : ℕ) (T B : PrimeSet) :=
  Exterior G p n T × PrimeSet × (Nat.Primes → G) × Finset ℕ × Prop × (ℕ → Option (Entry G p k B))

def record : Σ B, Archive G p k (Tame.level p hG) T B :=
  ⟨(B₀),tag (code E p k ℓ (B₀) move) T hp hG a⟩

private theorem same_sigma {A : Type} {D : A → Type} (f g : ∀ x, D x) (x y : A) :
    (⟨x,f x⟩ : Sigma D) = ⟨y,g y⟩ ↔ x = y ∧ f y = g y := by
  constructor
  · intro e
    have he := congrArg Sigma.fst e
    change x = y at he
    subst x
    exact ⟨rfl,eq_of_heq (Sigma.mk.inj e).2⟩
  · rintro ⟨rfl,h⟩
    rw [h]

theorem same_record (hn : noCollision X (x₀)) :
    record E p k ℓ move T hp hG b = record E p k ℓ move T hp hG a ↔
      tag (code E p k ℓ (B₀) move) T hp hG b = tag (code E p k ℓ (B₀) move) T hp hG a := by
  exact (same_sigma (D:=Archive G p k (Tame.level p hG) T)
    (fun B => tag (code E p k ℓ B move) T hp hG b)
    (fun B => tag (code E p k ℓ B move) T hp hG a) (retained E p (x₁)) (B₀)).trans
    ⟨And.right,fun h => ⟨retained_eq E p k ℓ (B₀) move T hp hG a b hn h,h⟩⟩

end Sites
end ECPoints.Exclusion.Pair
#print axioms ECPoints.Exclusion.Pair.Sites.same_record
