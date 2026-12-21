import Bridge.CurveLagrangian
import Bridge.UnramifiedKummer
import Bridge.CurveEuler

/-!
# The unramified positive image for local elliptic-curve representations

The local unramified classes form a good positive condition in the
archive's sense. Away from `p` they have exactly half the local dimension
for odd `p`. Consequently containment by any good positive condition
already gives equality. No assertion of geometric Kummer containment
is needed to construct this particular positive condition.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6200
namespace ECPoints.Curve
open ECPoints.Local Local.Unramified
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.LocalCoh Modularity.Def
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open Module Selmer Primitive ContinuousFibre ResidualRows ArithDual ArithDual.Audit
open scoped Topology ECPoints.Tate

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes)
local notation "k" => ZMod p

/-- The two OAI presentations of inertia agree. -/
theorem local_inertia_eq :
    North.inertia q = Arith.Local.inertia q := by
  ext g
  exact (North.mem_inertia_iff q).trans Arith.Local.mem_inertia_iff_norm.symm

theorem local_constant : IsLocallyConstant (localRep E p q) :=
  (IsLocallyConstant.iff_eventually_eq _).mpr (local_lc E p q)

/-- Unramified local classes in the archive. -/
def unramifiedAt : Submodule k (classesAt E p q) :=
  Unramified.classes (localRep E p q) (Arith.Local.inertia q)

theorem mem_unramifiedAt (x : classesAt E p q) :
    x ∈ unramifiedAt E p q ↔ ∃ a : placeCycles (localRep E p q) (𝓝),
      (∀ i ∈ North.inertia q, a.val i = 0) ∧
      (placeBoundaries (localRep E p q) (𝓝)).mkQ a = x := by
  rw [local_inertia_eq]
  exact mem_classes _

/-- A specific positive condition. This can be used even for ramified modules. -/
def unramifiedPositive : Positive (localRep E p q) (𝓝) :=
  Unramified.positive (Arith.Local.inertia q) (local_constant E p q)

theorem unramified_atPlace : FibreSubgroup.AtPlace (unramifiedPositive E p q) :=
  Unramified.atPlace _ _

theorem unramified_image : Pos (unramifiedPositive E p q) = unramifiedAt E p q :=
  positive_image _ _

theorem unramified_fixed :
    finrank k (unramifiedAt E p q) =
      finrank k (Representation.invariants (localRep E p q)) :=
  finrank_absolute (local_constant E p q)

private theorem unramified_sim (b : Coordinates p) (g : GLoc q) (x y : Leaf p) :
    duality p b (localRep E p q g x) (localRep E p q g y) =
      (atPrime p q).T g (duality p b x y) := by
  refine (volume_sim E p q b g x y).trans ?_
  rw [scalar_at]
  rfl

/-- The rank also equals that of the archive's residual second cohomology. -/
theorem unramified_second (b : Coordinates p) :
    finrank k (unramifiedAt E p q) = finrank k (localSecond E p q) := by
  have h₁ := (Euler.fixedEquiv (atPrime p q) (duality p b) (unramified_sim E p q b)
    (local_constant E p q)).finrank_eq
  have h₂ := Top.top_dim (atPrime p q) SESUpgrade.assemblyStep (local_constant E p q)
  have h₃ := (Tail.comparison (scalar_conditions p q).mul (local_lc E p q)).finrank_eq
  exact (finrank_absolute_boundary (local_constant E p q)).trans
    (h₁.trans (h₂.symm.trans h₃.symm))

/-- The archive's cochain-level goodness condition. -/
theorem unramified_good (b : Coordinates p) :
    (unramifiedPositive E p q).Good (volume p b) (localScalar p q) := by
  obtain ⟨F,⟨D⟩⟩ := exists_absolute q
  exact positive_good D (LocalCup.ofField (atPrime p q)) (duality p b)
    (unramified_sim E p q b) (local_constant E p q) (fun _ _ => rfl) (scalar_at p q)

theorem unramified_isotropic (b : Coordinates p) (x : classesAt E p q)
    (hx : x ∈ unramifiedAt E p q) (y : classesAt E p q) (hy : y ∈ unramifiedAt E p q) :
    localPairing E p q b x y = 0 := by
  rw [← unramified_image] at hx hy
  exact positive_zero (local_lc E p q) (scalar_conditions p q) (volume_sim E p q b)
    _ (unramified_good E p q b) x hx y hy

/-- Off the coefficient prime there is no Euler correction. -/
theorem unramified_half (hp : 3 ≤ p.val) (ne : p ≠ q) :
    finrank k (classesAt E p q) = 2 * finrank k (unramifiedAt E p q) := by
  rw [unramified_second E p q (realCoordinates E p hp),euler_away E p q hp ne]


/-- Self-annihilation for the actual local cup, with arbitrary coordinates. -/
theorem unramified_perp (b : Coordinates p) (hp : 3 ≤ p.val) (ne : p ≠ q)
    (x : classesAt E p q) :
    x ∈ unramifiedAt E p q ↔
      ∀ y ∈ unramifiedAt E p q, localPairing E p q b x y = 0 := by
  exact self_perp E p q b _ (unramified_isotropic E p q b) (unramified_half E p q hp ne) x

variable (P : Positive (localRep E p q) (𝓝))

/-- HalfLocal's required inequality under containment of unramified classes. -/
theorem unramified_lower (hp : 3 ≤ p.val) (ne : p ≠ q)
    (contains : unramifiedAt E p q ≤ Pos P) :
    finrank k (classesAt E p q) ≤ 2 * finrank k (Pos P) := by
  have := finite_at E p q
  rw [unramified_half E p q hp ne]
  exact Nat.mul_le_mul_left _ (Submodule.finrank_mono contains)

/-- Checking containment on cocycles is sufficient. -/
theorem unramified_contains
    (condition : ∀ a : placeCycles (localRep E p q) (𝓝),
      (∀ i ∈ North.inertia q, a.val i = 0) → a.val ∈ P.u1) :
    unramifiedAt E p q ≤ Pos P := by
  intro x hx
  obtain ⟨a,h,e⟩ := (mem_unramifiedAt E p q x).mp hx
  exact ⟨a,condition a h,e⟩

/-- A good positive image containing all unramified classes is exactly that image. -/
theorem unramified_unique (b : Coordinates p) (hp : 3 ≤ p.val) (ne : p ≠ q)
    (good : P.Good (volume p b) (localScalar p q)) (contains : unramifiedAt E p q ≤ Pos P) :
    Pos P = unramifiedAt E p q := by
  have := finite_at E p q
  have h := exact_size (local_lc E p q) (scalar_conditions p q) (volume_sim E p q b)
    (localLine p q).toLinearMap P (localLine p q).injective good
    (unramified_lower E p q P hp ne contains) (cup_at E p q b)
  have e : finrank k (classesAt E p q) = 2 * finrank k (Pos P) := h
  rw [unramified_half E p q hp ne] at e
  exact (Submodule.eq_of_le_of_finrank_le contains
    (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) e).symm.le).symm

#print axioms local_inertia_eq
#print axioms mem_unramifiedAt
#print axioms unramified_atPlace
#print axioms unramified_image
#print axioms unramified_fixed
#print axioms unramified_second
#print axioms unramified_good
#print axioms unramified_isotropic
#print axioms unramified_half
#print axioms unramified_perp
#print axioms unramified_lower
#print axioms unramified_contains
#print axioms unramified_unique
end ECPoints.Curve
