import Bridge.HaarFinitePrefixBasic

/-!
# The signed involution on the truncated square-free ring

The involution fixes scalar coefficients and negates every variable.
It is installed only locally for the one-pair calculation.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

namespace ECPoints.Conductor.HaarFinite.ReadRing

open scoped Classical

variable (K Q : Type) [CommRing K] (e : ℕ)
local notation "C₀" => Poly K Q e
local notation "t" => variableAt K Q e
local notation "β" => base K Q e

def negateVariables : C₀ →+* C₀ :=
  lift (j := e) (β) (fun i => -(t) i)
    (fun i => (neg_mul_neg ((t) i) ((t) i)).trans (square K Q e i)) (by
      intro T hT
      rw [Finset.prod_neg (s := T) (t), high _ _ _ _ hT, mul_zero])

theorem negate_base (a : K) : negateVariables K Q e ((β) a) = (β) a :=
  MvPolynomial.eval₂Hom_C (β) (fun i => -(t) i) a

theorem negate_variable (i : Q) : negateVariables K Q e ((t) i) = -(t) i :=
  MvPolynomial.eval₂Hom_X' (β) (fun i => -(t) i) i

theorem negate_twice (x : C₀) : negateVariables K Q e (negateVariables K Q e x) = x := by
  induction x using induction_on K Q e with
  | constant a => rw [negate_base, negate_base]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | mul a i ha =>
    rw [map_mul, map_mul, ha, negate_variable, map_neg, negate_variable, neg_neg]

@[instance_reducible] def signedStar : StarRing (C₀) where
  star := negateVariables K Q e
  star_involutive := negate_twice K Q e
  star_add := map_add _
  star_mul x y := (map_mul (negateVariables K Q e) x y).trans (mul_comm _ _)

theorem star_base (a : K) :
    letI := signedStar K Q e
    star ((β) a) = (β) a := negate_base K Q e a

theorem star_variable (i : Q) :
    letI := signedStar K Q e
    star ((t) i) = -(t) i := negate_variable K Q e i

theorem augmentation_star (x : C₀) :
    letI := signedStar K Q e
    augmentation K Q e (star x) = augmentation K Q e x := by
  change augmentation K Q e (negateVariables K Q e x) = _
  induction x using induction_on K Q e with
  | constant a => rw [negate_base]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  | mul a i ha =>
    rw [map_mul, negate_variable, map_mul, ha, map_neg, augmentation_variable, neg_zero,
      map_mul, augmentation_variable]

end ECPoints.Conductor.HaarFinite.ReadRing

#print axioms ECPoints.Conductor.HaarFinite.ReadRing.signedStar
#print axioms ECPoints.Conductor.HaarFinite.ReadRing.augmentation_star
