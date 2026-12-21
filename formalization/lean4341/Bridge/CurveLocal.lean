import Bridge.LocalScalar
import Bridge.LocalFields
import Bridge.Norm

/-!
# The residual local pairing for a rational elliptic curve

Use determinant coordinates on the residual plane. The comparison of
the local cyclotomic character and the restriction of the global one
is a consequence of naturality for roots of unity.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6000

namespace ECPoints.Curve
open OAI.NumberTheory.Transcendence Arith Arith.LocalCoh
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open Selmer Primitive ResidualRows ScalarRealization ArithDual
open ECPoints.Probe Module
open scoped Topology ECPoints.Tate

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes)
  (b : Coordinates p)
local notation "k" => ZMod p
local notation "V" => Leaf p

def localBase : Base p (GLoc p) where
  σ := MonoidHom.id _
  op := .id

theorem local_cycl (g : GLoc p) : cycl p (loc p g) = Local.cyc p g :=
  Local.cyclotomicCharacter_eq p (via p) (MulSemiringAction.toRingAut _ _ (loc p g))
    (MulSemiringAction.toRingAut _ _ g) (via_loc p g)

def localScalar : GLoc q →* k :=
  (Units.coeHom k).comp ((cycl₁ p).comp (loc q))

theorem at_p (g : GLoc p) : localScalar p p g = ((localBase p).w g).val := by
  change PadicInt.toZMod (cycl p (loc p g)).val = PadicInt.toZMod (Local.cyc p g).val
  rw [local_cycl]

def volume : Translation.Form k V where
  pair x y := Probe.bracket (b x) (b y)
  add := by intros; simp [Probe.bracket]; ring
  smul := by intros; simp [Probe.bracket]; ring
  skew := by intros; simp [Probe.bracket]; ring

def dualMap : V →ₗ[k] Module.Dual k V where
  toFun x :=
    { toFun := (volume p b).pair x
      map_add' := by intros; simp [volume,Probe.bracket]; ring
      map_smul' := by intros; simp [volume,Probe.bracket]; ring }
  map_add' x y := LinearMap.ext ((volume p b).add x y)
  map_smul' a x := LinearMap.ext ((volume p b).smul a x)

def duality : V ≃ₗ[k] Module.Dual k V :=
  LinearEquiv.ofBijective (dualMap p b) (by
    have h : Function.Injective (dualMap p b) := by
      refine (injective_iff_map_eq_zero _).mpr fun v e => ?_
      by_contra hv
      obtain ⟨f,hf⟩ := Probe.partner ((map_ne_zero_iff _ b.injective).mpr hv)
      have h : Probe.bracket (b v) (b (b.symm f)) = 0 := LinearMap.congr_fun e (b.symm f)
      simp [hf] at h
    exact ⟨h,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp h⟩)

theorem volume_sim (g : GLoc q) (x y : V) :
    (volume p b).pair (localRep E p q g x) (localRep E p q g y) =
      localScalar p q g * (volume p b).pair x y := by
  change Probe.bracket (b _) (b _) = _ * Probe.bracket (b x) (b y)
  have act (u : V) : b (localRep E p q g u) = plane E p b (loc q g) (b u) :=
    (localFrame E p q b).act g u
  rw [act,act]
  have h := ResidualImage.area (plane E p b (loc q g)) (b x) (b y)
  rw [plane_det] at h
  exact h

theorem local_lc : LC₁ (𝓝) (localRep E p q) :=
  (IsLocallyConstant.iff_eventually_eq _).mp
    (((Record.residual_lc E p).comp_continuous (continuous_loc q)).comp Units.val)

theorem scalar_conditions : Conditions (localScalar p q) (𝓝) where
  lc := (IsLocallyConstant.iff_eventually_eq _).mp
    (((IsLocallyConstant.iff_continuous _).mpr
      ((continuous_cycl₁ p).comp (continuous_loc q))).comp Units.val)
  mul g h U hU := by
    obtain ⟨P,hP,Q,hQ,e⟩ := mem_nhds_prod_iff.mp
      ((continuous_mul.continuousAt (x := (g,h))).preimage_mem_nhds hU)
    exact ⟨P,hP,Q,hQ,fun x hx y hy => @e (x,y) ⟨hx,hy⟩⟩

abbrev localPairing := localCup (local_lc E p q) (scalar_conditions p q) (volume_sim E p q b)

theorem cup_at_p : Function.Injective (localPairing E p p b) :=
  LocalCup.injective (LocalCup.ofBase (localBase p)) (duality p b) (local_lc E p p) (scalar_conditions p p)
    (volume_sim E p p b) (fun _ _ => rfl) (at_p p)

theorem finite_at_p : Finite (PlaceH1 (localRep E p p) (𝓝)) := by
  have : Finite (placeCycles (localRep E p p) (𝓝)) := by
    rw [LocalCup.cycles_eq]
    exact Modularity.Def.LocalEP.finiteZ (localBase p)
      ((IsLocallyConstant.iff_eventually_eq _).mpr (local_lc E p p))
  exact Finite.of_surjective _ (placeBoundaries (localRep E p p) (𝓝)).mkQ_surjective


open Selmer.ArithDual.Audit ContinuousFibre

abbrev scalarAt := (scalar_conditions p q).H2
abbrev classesAt := PlaceH1 (localRep E p q) (𝓝)
abbrev scalarAtP := scalarAt p p
abbrev classesAtP := classesAt E p p

/-- A coordinate on H². No global normalization is asserted. -/
def atPLine : scalarAtP p ≃ₗ[k] k :=
  LocalCup.coordinate (LocalCup.ofBase (localBase p)) (scalar_conditions p p) (at_p p)

/-- Every injective normalization gives perfect duality. -/
def perfectOf (fin : Finite (classesAt E p q)) (cup : Function.Injective (localPairing E p q b))
    (I : scalarAt p q →ₗ[k] k) (hi : Function.Injective I) :
    classesAt E p q ≃ₗ[k] Module.Dual k (classesAt E p q) := by
  letI := fin
  let A := post I (localPairing E p q b)
  have inj : Function.Injective A := by
    intro u v h
    apply cup
    exact LinearMap.ext fun w => hi (LinearMap.congr_fun h w)
  exact LinearEquiv.ofBijective A ⟨inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp inj⟩

/-- The positive part can be arbitrary. No isotropy or dimension
hypothesis on it is needed to construct the test columns. -/
theorem crossOf (fin : Finite (classesAt E p q)) (cup : Function.Injective (localPairing E p q b))
    (I : scalarAt p q →ₗ[k] k) (hi : Function.Injective I)
    (P : Positive (localRep E p q) (𝓝))
    (d : Basis (Fin (finrank k (Pos P))) k (Pos P)) :
    Cross (local_lc E p q) (scalar_conditions p q) (volume_sim E p q b) I P d := by
  let := fin
  let B := (perfectOf E p q b fin cup I hi).toLinearMap
  have inj : Function.Injective (B.domRestrict (Pos P)) :=
    fun _ _ e => Subtype.ext ((perfectOf E p q b fin cup I hi).injective e)
  choose v hv using fun j => right_witness _ inj (d.coord j)
  choose y hy using fun j => (placeBoundaries (localRep E p q) (𝓝)).mkQ_surjective (v j)
  refine ⟨y,fun i j => ?_⟩
  rw [hy]
  change (B.domRestrict (Pos P)).flip (v j) (d i) = _
  rw [hv,Basis.coord_apply,Basis.repr_self_apply]

/-- Every injective normalization gives perfect duality. -/
def perfectAtP (I : scalarAtP p →ₗ[k] k) (hi : Function.Injective I) :
    classesAtP E p ≃ₗ[k] Module.Dual k (classesAtP E p) :=
  perfectOf E p p b (finite_at_p E p) (cup_at_p E p b) I hi

theorem cross_at_p (I : scalarAtP p →ₗ[k] k) (hi : Function.Injective I)
    (P : Positive (localRep E p p) (𝓝))
    (d : Basis (Fin (finrank k (Pos P))) k (Pos P)) :
    Cross (local_lc E p p) (scalar_conditions p p) (volume_sim E p p b) I P d :=
  crossOf E p p b (finite_at_p E p) (cup_at_p E p b) I hi P d

end ECPoints.Curve

#print axioms ECPoints.Curve.local_cycl
#print axioms ECPoints.Curve.cup_at_p
#print axioms ECPoints.Curve.finite_at_p
#print axioms ECPoints.Curve.atPLine
#print axioms ECPoints.Curve.perfectAtP
#print axioms ECPoints.Curve.cross_at_p
