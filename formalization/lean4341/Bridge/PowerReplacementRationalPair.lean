import Bridge.PowerReplacementRationalPosition

/-!
# The two fixed fields attached to a width-one observation

The chosen subgroup above the common intersection may be any member
of its orbit. Both are subgroups of the actual finite observation group.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 150000
namespace ECPoints.Exclusion.PrimeIdeals
open Filter Module NumberField
open OAI.NumberTheory.RankCircuits hiding FinPlace
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open scoped Classical Topology

structure OrbitTest {G : Type} [Group G] (R : G → Prop) (N : ℕ) where
  idx : Type
  finite : Finite idx
  cap : Nat.card idx ≤ N
  point : idx
  base : Subgroup G
  part : idx → Subgroup G
  orbit : Orbit base part
  event : ∀ g, R g ↔ star base part g

section Construct
variable {G Y V : Type} [Group G] [Group Y] [Group V] [Finite Y]
    (p : Nat.Primes) (f : G →* Y)
    (hY : Nat.card Y ∣ p.val * (p.val^2 - 1))
    (r : G →* V) (R : V → Prop) (N : ℕ)
    (restrict : ∀ y, R y → ∃ g, r g = y)

def linearTest (onto : Function.Surjective f) (hide : r.ker ≤ f.ker)
    (test : ∀ g, R (r g) ↔ (f g) ^ p.val = 1 ∧ f g ≠ 1)
    (le : p.val+1 ≤ N) (i : Sylow p.val Y) : OrbitTest R N where
  idx := Sylow p.val Y
  finite := inferInstance
  cap := (sylow_count p hY).trans le
  point := i
  base := f.ker.map r
  part j := ((j : Subgroup Y).comap f).map r
  orbit := (projected_orbit p hY f onto).image r hide
  event := star_image r hide R restrict fun g => (test g).trans (projected_star p hY f g).symm

def affineTest (X : Type) [MulAction G X] [Finite X] (ht : Affine.Transport f X)
    (hide : r.ker ≤ Affine.common f X)
    (test : ∀ g, R (r g) ↔ ((f g) ^ p.val = 1 ∧ f g ≠ 1) ∧ ∃ x : X, g • x = x)
    (le : (p.val+1) * Nat.card X ≤ N) (i : Sylow p.val Y) (x : X) : OrbitTest R N where
  idx := Affine.Positions p f X
  finite := inferInstance
  cap := (Affine.position_count p f X hY).trans le
  point := Affine.position p f X i x
  base := (Affine.common f X).map r
  part j := (Affine.atPosition p f X j).map r
  orbit := (Affine.position_orbit p f X hY ht).image r hide
  event := star_image r hide R restrict fun g =>
    (test g).trans (Affine.position_star p f X hY ht g).symm

end Construct

variable (M : IntermediateField ℚ QB) [NumberField M] [IsGalois ℚ M]
    {R : Gal(M/ℚ) → Prop} {N : ℕ} (Q : OrbitTest R N)

def PairIdeals (t ε : ℝ) := AtFixed M Q.base t ε ∧ AtFixed M (Q.part Q.point) t ε

theorem pair_error (S : Finset Nat.Primes) {P : ℕ} {X t ε : ℝ} (hp : 0 < P)
    (hx : (P : ℝ) ≤ X) (hs : Discriminant.radical S M ∣ P) (ht : 0 ≤ t)
    (hR : Stable R) (h : PairIdeals M Q t ε) :
    PrimeError M R t (2 * N * (ε + (Real.sqrt t + S.card + Real.log X / Real.log 2))) := by
  let _ := Q.finite
  have he := star_error M S hp hx hs ht Q.orbit Q.point R hR Q.event h.1 h.2
  have hn := (abs_nonneg _).trans (fixed_bound M S hp hx hs ht _ h.1)
  exact he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr Q.cap) (by norm_num)) hn)

end ECPoints.Exclusion.PrimeIdeals

#print axioms ECPoints.Exclusion.PrimeIdeals.linearTest
#print axioms ECPoints.Exclusion.PrimeIdeals.affineTest
#print axioms ECPoints.Exclusion.PrimeIdeals.pair_error
