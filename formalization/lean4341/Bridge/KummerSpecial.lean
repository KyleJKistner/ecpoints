import Bridge.KummerPoints
import Bridge.Points
import OAI.NumberTheory.Transcendence.Modularity.EC.Torsion

/-!
# Prime-to-residue-characteristic torsion under good reduction

Use OAI's cardinality theorem for a nonsingular elliptic curve in arbitrary
characteristic. A reduction map on local geometric points then identifies
prime-to-q torsion over both algebraic closures, and hence on rational
points by the Frobenius and inertia conditions.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6200
namespace ECPoints.Curve
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open Selmer Primitive Bar ContinuousFibre ResidualRows KummerPreimage
open WeierstrassCurve Function Filter Module
open ECPoints.Local
open scoped Topology ECPoints.Tate

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes)
local notation "k" => ZMod p

open OAI.NumberTheory.Transcendence.Modularity

/-- Transfer the characteristic-independent prime-to-characteristic torsion
count through the existing equivalence with affine points. -/
theorem affine_torsion_card {K : Type} [Field K] [IsAlgClosed K]
    (C : WeierstrassCurve K) [C.IsElliptic] {n : ℕ} (hn : (n : K) ≠ 0) :
    Nat.card (Pull n (0 : Pt C)) = n ^ 2 := by
  let T := model C
  let e : T.Pt ≃+ Pt C := affine T
  let b : T.torsion n ≃ Pull n (0 : Pt C) :=
    { toFun x := ⟨e x.val,by
        rw [← map_nsmul,show n • x.val = 0 from (TateModule.mem_torsion ..).mp x.property,
          map_zero]⟩
      invFun y := ⟨e.symm y.val,(TateModule.mem_torsion ..).mpr (by
        rw [← map_nsmul,y.property,map_zero])⟩
      left_inv x := Subtype.ext (e.symm_apply_apply x.val)
      right_inv y := Subtype.ext (e.apply_symm_apply y.val) }
  exact (Nat.card_congr b).symm.trans (T.card_torsion hn)

variable {q} {W : WeierstrassCurve ℤ_[q]}

/-- Full local geometric reduction with its equivariance properties.
A choice of coordinates on the good model is allowed. -/
structure ReductionData (E : WeierstrassCurve ℚ) (W : WeierstrassCurve ℤ_[q]) where
  r : localGeom E q →+ Pt (isle W)
  detects : Reduction.Detects q r
  inert : ∀ g ∈ inertia q, ∀ x, r (localAction E q g x) = r x
  froben : ∀ x, r (localAction E q (frob q) x) = Island.fr (shoal W) (kL q) (r x)

def reductionData (h : Hosts E W) [(shoal W).IsElliptic] : ReductionData E W :=
  let r := local_reduction E h
  ⟨r.choose,r.choose_spec.1,r.choose_spec.2.1,r.choose_spec.2.2⟩

namespace ReductionData
variable {E} (R : ReductionData E W)

omit [E.IsElliptic] in
/-- Injectivity for geometric torsion whose order is prime to q. -/
theorem injective {n : ℕ} (hn : ¬q.val ∣ n)
    {x y : localGeom E q} (hx : n • x = 0) (hy : n • y = 0) (e : R.r x = R.r y) : x = y := by
  apply sub_eq_zero.mp
  apply R.detects _ n hn
  · rw [smul_sub,hx,hy,sub_self]
  · rw [map_sub,e,sub_self]

/-- Existence of a lift of the same torsion level, by both geometric counts. -/
theorem lift [(shoal W).IsElliptic] {n : ℕ} (hn : ¬q.val ∣ n)
    (x : Pt (isle W)) (hx : n • x = 0) :
    ∃ y : localGeom E q, n • y = 0 ∧ R.r y = x := by
  have nn : n ≠ 0 := fun h => hn (h.symm ▸ dvd_zero _)
  let f : Pull n (0 : localGeom E q) → Pull n (0 : Pt (isle W)) :=
    fun t => ⟨R.r t.val,by rw [← map_nsmul,t.property,map_zero]⟩
  have inj : Injective f := fun a b e => Subtype.ext
    (R.injective hn a.property b.property (congrArg Subtype.val e))
  have card : Nat.card (Pull n (0 : localGeom E q)) =
      Nat.card (Pull n (0 : Pt (isle W))) := by
    rw [(Reef.geometry.fibrous _) n nn 0]
    exact (affine_torsion_card (isle W)
      ((CharP.cast_eq_zero_iff (kL q) q.val n).not.mpr hn)).symm
  have : Finite (Pull n (0 : localGeom E q)) := (Reef.geometry.fibrous _).finite nn _
  have : Finite (Pull n (0 : Pt (isle W))) :=
    Nat.finite_of_card_ne_zero (by
      rw [← card,(Reef.geometry.fibrous _) n nn 0]
      exact pow_ne_zero _ nn)
  obtain ⟨e⟩ := Finite.card_eq.mp card
  obtain ⟨y,hy⟩ := (Finite.injective_iff_surjective_of_equiv e).mp inj ⟨x,hx⟩
  exact ⟨y.val,y.property,congrArg Subtype.val hy⟩


omit [E.IsElliptic] in
/-- A point whose prime-to-q multiple and reduction are rational is itself rational. -/
theorem rational_lift {n : ℕ} (hn : ¬q.val ∣ n)
    (y : localGeom E q) (hy : n • y ∈ (rationalMap E q).range) (fix : R.r y ∈ residueFixed W) :
    y ∈ (rationalMap E q).range := by
  let a := fun _ : GLoc q => (0 : localGeom E q)
  have crossed (g h : GLoc q) : a (g*h) = localAction E q g (a h) + a g := by
    dsimp only [a]
    rw [map_zero,add_zero]
  have rigid (g : GLoc q) (hr : R.r (localAction E q g y) = R.r y) : localAction E q g y = y := by
    apply sub_eq_zero.mp
    apply R.detects _ n hn
    · rw [smul_sub,← map_nsmul,(rational_iff E q _).mp hy g,sub_self]
    · rw [map_sub,hr,sub_self]
  have inertY (i : GLoc q) (hi : i ∈ inertia q) : localAction E q i y = y :=
    rigid i (R.inert i hi y)
  have fr : localAction E q (frob q) y = y :=
    rigid _ ((R.froben y).trans ((mem_residueFixed W _).mp fix))
  have full := extend_primitive E q a (IsLocallyConstant.const _) crossed
    (fun _ _ => rfl) y inertY (sub_eq_zero.mpr fr)
  exact (rational_iff E q y).mpr (fun g => sub_eq_zero.mp (full g))

/-- The induced reduction map on local rational points with values in
the special curve over the prime field. -/
def toSpecial : localPoints E q →+ Pt (shoal W) :=
  (residueEquiv W).symm.toAddMonoidHom.comp
    ((R.r.comp (rationalMap E q)).codRestrict (residueFixed W) fun x =>
      (mem_residueFixed W _).mpr ((R.froben _).symm.trans
        (congrArg R.r ((rational_iff E q (rationalMap E q x)).mp ⟨x,rfl⟩ _))))

omit [E.IsElliptic] in
theorem special_spec (x : localPoints E q) :
    (residueEquiv W (R.toSpecial x)).val = R.r (rationalMap E q x) :=
  congrArg Subtype.val ((residueEquiv W).apply_symm_apply _)

omit [E.IsElliptic] in
theorem special_injective {n : ℕ} (hn : ¬q.val ∣ n)
    {x y : localPoints E q} (hx : n • x = 0) (hy : n • y = 0)
    (e : R.toSpecial x = R.toSpecial y) : x = y := by
  apply Pt.act_injective (A := E) (algebraMap ℚ_[q] (QL q))
  apply R.injective hn
  · rw [← map_nsmul,hx,map_zero]
  · rw [← map_nsmul,hy,map_zero]
  · change R.r (rationalMap E q x) = R.r (rationalMap E q y)
    rw [← R.special_spec,← R.special_spec,e]

/-- A compatible division equation over the prime field lifts uniquely over
the local field. This works for any multiplier prime to q. -/
theorem special_division [(shoal W).IsElliptic] {n : ℕ} (hn : ¬q.val ∣ n)
    (x : localPoints E q) (a : Pt (shoal W)) (ha : n • a = R.toSpecial x) :
    ∃! y : localPoints E q, n • y = x ∧ R.toSpecial y = a := by
  have nn : n ≠ 0 := fun h => hn (h.symm ▸ dvd_zero _)
  let j := rationalMap E q
  obtain ⟨t,ht⟩ := (Reef.geometry.fibrous (spread E (QL q))).divide nn (j x)
  let b := residueEquiv W a
  have hb : n • b.val = R.r (j x) := by
    have h : n • b = residueEquiv W (R.toSpecial x) := by
      dsimp only [b]
      rw [← map_nsmul,ha]
    exact (congrArg Subtype.val h).trans (R.special_spec x)
  have ht' : n • (R.r t - b.val) = 0 := by
    rw [smul_sub,hb,← map_nsmul,ht,sub_self]
  obtain ⟨u,hu,hr⟩ := R.lift hn _ ht'
  have e : n • (t-u) = j x := by rw [smul_sub,ht,hu,sub_zero]
  have e' : R.r (t-u) = b.val := by rw [map_sub,hr,sub_sub_cancel]
  obtain ⟨y,hy⟩ := R.rational_lift hn (t-u) ⟨x,e.symm⟩ (e'.symm ▸ b.property)
  have kill : n • y = x := by
    apply (show Injective j from Pt.act_injective _)
    rw [map_nsmul,hy,e]
  have ey : R.toSpecial y = a := by
    apply (residueEquiv W).injective
    apply Subtype.ext
    rw [R.special_spec,hy]
    exact e'
  refine ⟨y,⟨kill,ey⟩,?_⟩
  intro z hz
  apply sub_eq_zero.mp
  apply R.special_injective hn
  · rw [smul_sub,hz.1,kill,sub_self]
  · exact smul_zero _
  · rw [map_sub,hz.2,ey,sub_self,map_zero]

/-- Every special point of order prime to q has a unique lift of the
same torsion level among the local rational points. -/
theorem special_lift [(shoal W).IsElliptic] {n : ℕ} (hn : ¬q.val ∣ n)
    (x : Pt (shoal W)) (hx : n • x = 0) :
    ∃! y : localPoints E q, n • y = 0 ∧ R.toSpecial y = x :=
  R.special_division hn 0 x (hx.trans (map_zero _).symm)

end ReductionData

theorem residueDepth_eq (W : WeierstrassCurve ℤ_[q]) :
    residueDepth p W = padicValNat p.val (Nat.card (Pt (shoal W))) :=
  congrArg (padicValNat p.val) (Nat.card_congr (residueEquiv W).symm.toEquiv)

#print axioms affine_torsion_card
#print axioms reductionData
#print axioms ReductionData.lift
#print axioms ReductionData.rational_lift
#print axioms ReductionData.special_injective
#print axioms ReductionData.special_division
#print axioms ReductionData.special_lift
#print axioms residueDepth_eq
end ECPoints.Curve
