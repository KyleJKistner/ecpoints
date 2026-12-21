import Bridge.PowerFixed
import Bridge.PowerLattice
import Bridge.LocalTupleChart

/-!
# An actual integral lattice for the local relative norm-zero group

The image of the local character can have any order dividing N. In
particular this includes unramified and trivial characters.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 6400
namespace ECPoints.Global.PowerLocal
open Selmer KummerPreimage ECPoints.PadicChart Filter Topology Function Primitive
open OAI.NumberTheory.RankCircuits.XL Gal North Reef
open scoped Fin.CommRing Classical ECPoints.Tate
open ECPoints.RelativeTwist
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes) (a : ℕ)
local notation "N" => p.val^(a+1)
local notation "h" => pow_succ p.val a
local notation "B" => kernel (pow_succ p.val a)
local notation "A" => Curve.localGeom E q
local notation "V" => Tuples (B) (A)
variable (χ : Additive (GLoc q) →+ Fin (p.val^(a+1))) (lc : LC₁ (𝓝) (fun g => χ (.ofMul g)))
local notation "U" => action (B) (Curve.localAction E q) χ


include lc in
omit [E.IsElliptic] in
theorem orbit (x : V) : LC₁ (𝓝) (fun g => (U) g x) := by
  intro g
  have all : ∀ᶠ y in 𝓝 g, ∀ i, Curve.localAction E q y (x.val i) =
      Curve.localAction E q g (x.val i) := eventually_all.mpr fun i =>
    (IsLocallyConstant.iff_eventually_eq _).mp (Curve.local_orbit E q _) _
  filter_upwards [lc g,all] with y hy he
  apply Subtype.ext
  funext i
  rw [action_apply,action_apply,hy,he]

include lc in
theorem exists_chart :
    ∃ L : AddSubgroup (rational (U)), L.FiniteIndex ∧
      Nonempty (L ≃+ (Fin (p.val^a) → Fin (p.val-1) → ℤ_[q])) := by
  obtain ⟨j,hj,hf,rot⟩ := Twist.geometric E χ lc
    (Twist.action (Curve.localAction E q) χ) (AddEquiv.refl _) (fun _ _ _ => rfl)
  obtain ⟨L,fin,⟨e⟩⟩ := Normal.fixed_lattice (h) (Curve.localAction E q) χ (U)
    (AddEquiv.refl _) (fun _ _ => rfl) j hj hf rot
  exact ⟨L,fin,⟨e.trans (tails (h))⟩⟩


def lattice : PointLattice (rational (U)) p.val
    (p.val^a * (if q.val = p.val then 1 else 0)) := by
  let H := exists_chart E p q a χ lc
  letI : Finite (rational (U) ⧸ H.choose) :=
    AddSubgroup.finiteIndex_iff_finite_quotient.mp H.choose_spec.1
  exact ofChart H.choose H.choose_spec.2.some
    ((Nat.irreducible_iff_nat_prime p.val).mpr p.property)
    ((Nat.irreducible_iff_nat_prime q.val).mpr q.property)
    (Bridge.uniform _) PadicInt.toZMod (Twist.kill _) (Nat.card_zmod _)

theorem divisible (x : V) : ∃ y, p.val • y = x := by
  let e := primitiveEquiv (h) (A)
  obtain ⟨y,hy⟩ := PrimePowerSwitch.divisible (h)
    ((Reef.geometry.fibrous (spread E (QL q))).divide p.property.ne_zero) (e.symm x)
  exact ⟨e y,by rw [← map_nsmul,hy,e.apply_symm_apply]⟩

end ECPoints.Global.PowerLocal

#print axioms ECPoints.Global.PowerLocal.lattice
#print axioms ECPoints.Global.PowerLocal.divisible
