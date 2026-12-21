import Bridge.CurveKummer
import Bridge.UnramifiedRank

/-!
# The local Kummer subspace in the residual rows

Identify the two first cohomology quotients, realize the Kummer image
as a subspace and express its dimension in terms of the index on points.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 5300
namespace ECPoints.Curve
open Selmer Primitive Bar ContinuousFibre ResidualRows FibreSubgroup
open Module Local.Unramified KummerPreimage
open scoped Topology ECPoints.Tate

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes)
local notation "k" => ZMod p

abbrev pointSubspace :=
  AddSubgroup.toZModSubmodule p.val (localKummer E p q)

def kummerSpace : Submodule k (classesAt E p q) :=
  (pointSubspace E p q).map ((archiveEquiv (localRep E p q)).symm).toLinearMap

theorem mem_kummerSpace (x : classesAt E p q) :
    x ∈ kummerSpace E p q ↔ archiveEquiv (localRep E p q) x ∈ localKummer E p q := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    change archiveEquiv (localRep E p q) ((archiveEquiv (localRep E p q)).symm y) ∈ _
    rw [LinearEquiv.apply_symm_apply]
    exact hy
  · exact fun hx => ⟨_,hx,(archiveEquiv (localRep E p q)).symm_apply_apply x⟩

theorem kummer_principal (a : placeCycles (localRep E p q) (𝓝)) :
    (placeBoundaries _ _).mkQ a ∈ kummerSpace E p q ↔
      Principal (localAction E q) (localEmbed E p q ∘ a.val) := by
  rw [mem_kummerSpace,archiveEquiv_mk]
  exact Wild.mem_kummer (E := (localData E p q).toEmbedding) (N := (𝓝)) a

def pointsEquiv : localQuot E p q ≃+ kummerSpace E p q :=
  let e := (archiveEquiv (localRep E p q)).symm
  (kummerImage E p q).trans
    (Submodule.equivMapOfInjective e.toLinearMap e.injective (pointSubspace E p q)).toAddEquiv

theorem finite_quot : Finite (localQuot E p q) := by
  let := finite_at E p q
  exact Finite.of_equiv _ (pointsEquiv E p q).symm.toEquiv

theorem quotient_order :
    Nat.card (localQuot E p q) = p.val ^ finrank k (kummerSpace E p q) := by
  let := finite_at E p q
  rw [Nat.card_congr (pointsEquiv E p q).toEquiv,Module.natCard_eq_pow_finrank (K := k)]
  simp

theorem torsion_order :
    Nat.card (AddSubgroup.torsionBy (localPoints E q) (p.val : ℤ)) =
      p.val ^ finrank k (Representation.invariants (localRep E p q)) := by
  rw [Nat.card_congr (localFixed E p q),Module.natCard_eq_pow_finrank (K := k)]
  simp

def PointIndex : Prop := Nat.card (localQuot E p q) =
    (if p = q then p.val else 1) *
      Nat.card (AddSubgroup.torsionBy (localPoints E q) (p.val : ℤ))

theorem index_iff : PointIndex E p q ↔ finrank k (kummerSpace E p q) =
    finrank k (Representation.invariants (localRep E p q)) + if q = p then 1 else 0 := by
  have h : (if p = q then p.val else 1) = p.val ^ (if q = p then 1 else 0 : ℕ) := by
    by_cases e : p = q <;> simp [e,Ne.symm]
  rw [PointIndex,quotient_order,torsion_order,h,mul_comm,← pow_add]
  exact (Nat.pow_right_injective p.property.two_le).eq_iff

theorem kummer_half_iff (hp : 3 ≤ p.val) :
    finrank k (classesAt E p q) = 2 * finrank k (kummerSpace E p q) ↔ PointIndex E p q := by
  rw [index_iff,euler_fixed E p q hp]
  omega

end ECPoints.Curve

#print axioms ECPoints.Curve.pointsEquiv
#print axioms ECPoints.Curve.finite_quot
#print axioms ECPoints.Curve.kummer_half_iff
