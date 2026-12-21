import Bridge.LocalTwistTuples
import Bridge.CurveKummer
import Bridge.Twist
import Selmer.GeoRankPlace

/-!
# Local charts for the actual cyclic twists in the archived frame

The source is the global zero-sum tuple action of the elliptic curve,
twisted by the given continuous character. The target uses the local
geometric points, twisted by the restricted character. All fields of
the archive's LocalChart, including its integral lattice, are supplied.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 4000
namespace ECPoints.PadicChart
open Filter Topology

set_option synthInstance.maxHeartbeats 180000
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open Selmer Selmer.SwitchRing.Frame Arithmetic KummerPreimage Primitive
open scoped Fin.NatCast ECPoints.Tate

namespace Twist

section Basic

theorem compact (G : Type*) [TopologicalSpace G] [CompactSpace G] : Wild.Compact (𝓝 : G → _) := by
  intro U h
  obtain ⟨s,_,hs⟩ := isCompact_univ.elim_nhds_subcover U fun x _ => h x
  refine ⟨s, fun x => ?_⟩
  obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  exact ⟨i,hi,hx⟩

def map {p : ℕ} {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) : Tuples p A →+ Tuples p B where
  toFun x := ⟨fun i => f (x.val i), (map_sum f _ _).symm.trans
    ((congrArg f (show ∑ i, x.val i = 0 from x.property)).trans (map_zero f))⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' x y := Subtype.ext (funext fun i => map_add f (x.val i) (y.val i))

lemma map_injective {p : ℕ} {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {f : A →+ B} (hf : Function.Injective f) : Function.Injective (map (p := p) f) := by
  intro x y h
  exact Subtype.ext (funext fun i => hf (congrFun (congrArg Subtype.val h) i))

variable {p : ℕ} {J k A B : Type} [AddCommGroup A] [AddCommGroup B]
    [CommRing J] [StarRing J] [Field k] (C : Cyclo.Data J k p)

def linear [Module C.order A] [Module C.order B] (f : A →+ B)
    (h : ∀ x, f (C.rootInOrder • x) = C.rootInOrder • f x) :
    A →ₗ[C.order] B where
  toFun := f
  map_add' := map_add f
  map_smul' s x := by
    let F : AddMonoid.End (A × B) := AddMonoidHom.mk'
      (fun y => (0, f y.1)) (fun y z => Prod.ext (zero_add _).symm (map_add f _ _))
    have hF (y : A × B) : F (C.rootInOrder • y) = C.rootInOrder • F y :=
      Prod.ext (smul_zero _).symm (h _)
    exact congrArg Prod.snd (C.commute_order F hF s (x,0))

def linearMap [NeZero p] (hp : Irreducible p) (f : A →+ B) :
    letI := tupleModule C hp A
    letI := tupleModule C hp B
    Tuples p A →ₗ[C.order] Tuples p B := by
  letI := tupleModule C hp A
  letI := tupleModule C hp B
  refine linear C (map f) ?_
  intro x
  rw [tuple_root C hp,tuple_root C hp]
  rfl

end Basic

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes)

abbrev localU (χ : Additive (GLoc q) →+ Fin p.val) :=
  action (Curve.localAction E q) χ

section Local
variable (χ : Additive (GLoc q) →+ Fin p.val) (lc : LC₁ (𝓝) (fun g => χ (.ofMul g)))

include lc in
omit [E.IsElliptic] in
theorem orbit (x : Tuples p.val (Curve.localGeom E q)) :
    LC₁ (𝓝) (fun g => localU E p q χ g x) := by
  intro g
  have h : ∀ᶠ y in 𝓝 g, ∀ i, Curve.localAction E q y (x.val i) =
      Curve.localAction E q g (x.val i) := eventually_all.mpr fun i =>
    (IsLocallyConstant.iff_eventually_eq _).mp (Curve.local_orbit E q _) _
  filter_upwards [lc g,h] with y hy he
  apply Subtype.ext
  funext i
  rw [localU,action_apply,action_apply,hy,he]

include lc in
theorem exists_local :
    ∃ L : AddSubgroup (rational (localU E p q χ)), L.FiniteIndex ∧
      Nonempty (L ≃+ (Fin (p.val-1) → ℤ_[q])) :=
  local_chart E χ lc _ (AddEquiv.refl _) (fun _ _ _ => rfl)

include lc in
theorem local_index (m : ℕ) :
    let Y := rational (localU E p q χ)
    Nat.card (Y ⧸ (nsmulAddMonoidHom (α := Y) (p.val^m)).range) =
      p.val^((if p = q then m else 0)*(p.val-1)) *
        Nat.card (AddSubgroup.torsionBy Y ((p.val^m : ℕ) : ℤ)) := by
  intro Y
  have eq : (if p = q then m else 0) = (if p.val = q.val then m else 0) :=
    if_congr ⟨fun h => congrArg Subtype.val h,Subtype.ext⟩ rfl rfl
  rw [eq]
  exact prime_power_index E χ lc _ (AddEquiv.refl _) (fun _ _ _ => rfl) _ m p.property

theorem kill : PadicInt.toZMod (q.val : ℤ_[q]) = 0 := by
  rw [map_natCast,ZMod.natCast_self]

include lc in
theorem wild (h : q = p) : Wild.LatticeAt p.val (rational (localU E p q χ)) := by
  subst q
  obtain ⟨L,hf,⟨e⟩⟩ := exists_local E p p χ lc
  exact PointLattice.wild L e (Tate.data E p).prime PadicInt.toZMod
    (Bridge.uniform _) (kill _)

end Local

section Global

variable {J : Type} [CommRing J] [StarRing J] (C : Cyclo.Data J (ZMod p) p.val)
  (c : Complete C.π) (χ : Additive GQ →+ Fin p.val) (lc : LC₁ (𝓝) (fun g => χ (.ofMul g)))

def restrictChar := χ.comp (MonoidHom.toAdditive (loc q))

include lc in
lemma restrict_lc : LC₁ (𝓝) (fun g => restrictChar p q χ (.ofMul g)) :=
  fun g => (continuous_loc q).continuousAt.eventually (lc (loc q g))

abbrev globalU :=
  letI := tupleModule C (Tate.data E p).prime (Tate.Geom E)
  let U := tupleModel C (Tate.data E p).prime (Tate.Geom E)
  pointTwist (U.plain (Tate.data E p) c) χ

lemma globalU_apply (g : GQ) (x : Tuples p.val (Tate.Geom E)) (i : Fin p.val) :
    (globalU E p C c χ g x).val i = Tate.act E g (x.val (i - χ (.ofMul g))) := by
  let := tupleModule C (Tate.data E p).prime (Tate.Geom E)
  let U := tupleModel C (Tate.data E p).prime (Tate.Geom E)
  change U.coord (pointTwist (U.plain (Tate.data E p) c) χ g x) i =
    Tate.act E g (U.coord x (i - χ (.ofMul g)))
  rw [pointTwist_apply,U.rotate_pow,U.action_apply,Fin.cast_val_eq_self,sub_eq_add_neg]

abbrev viaMap := map (p := p.val) (Pt.act (A := E) (via q))

lemma equiv (g : GLoc q) (x : Tuples p.val (Tate.Geom E)) :
    viaMap E p q (globalU E p C c χ (loc q g) x) =
      localU E p q (restrictChar p q χ) g (viaMap E p q x) := by
  apply Subtype.ext
  funext i
  change Pt.act (via q) ((globalU E p C c χ (loc q g) x).val i) = _
  rw [globalU_apply,localU,action_apply]
  let P := x.val (i - χ (.ofMul (loc q g)))
  change Pt.act (via q) (Pt.act (loc q g : QB →+* QB) P) =
    Pt.act (g : QL q →+* QL q) (Pt.act (via q) P)
  rw [Pt.act_act,Pt.act_act]
  exact congrArg (fun r => Pt.act r P) (RingHom.ext (via_loc q g))

lemma first (b : Tuples p.val (Curve.localGeom E q)) :
    letI := tupleModule C (Tate.data E p).prime (Curve.localGeom E q)
    C.uniformInOrder • b = 0 → ∃ a, viaMap E p q a = b := by
  let := tupleModule C (Tate.data E p).prime (Curve.localGeom E q)
  intro hb
  let D := Tate.data E p
  let U := tupleModel C D.prime (Curve.localGeom E q)
  have hk : b ∈ ((C.integralOrder D.prime D.size).isogeny _).ker :=
    AddMonoidHom.mem_ker.mpr hb
  have h (i) : b.val i = b.val 0 := (U.fixed_iff D.prime D.size b).mp hk i
  have hz : p.val • b.val 0 = 0 := AddMonoidHom.mem_ker.mp
    (U.evaluate D.prime D.size ⟨b,hk⟩).property
  obtain ⟨v,hv⟩ := Curve.embed_full E p q _ hz
  let x := (D.first v).val
  have hx : p.val • x = 0 := AddMonoidHom.mem_ker.mp (D.first v).property
  have hs : ∑ _ : Fin p.val, x = 0 := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,hx]
  exact ⟨⟨fun _ => x,hs⟩,Subtype.ext (funext fun i => hv.trans (h i).symm)⟩

def localChart :
    letI := tupleModule C (Tate.data E p).prime (Tate.Geom E)
    LocalChart C (globalU E p C c χ) (loc q) (𝓝) q.val := by
  letI := tupleModule C (Tate.data E p).prime (Tate.Geom E)
  letI := tupleModule C (Tate.data E p).prime (Curve.localGeom E q)
  let ψ := restrictChar p q χ
  have cp := restrict_lc p q χ lc
  let hL := exists_local E p q ψ cp
  let U := tupleModel C (Tate.data E p).prime (Curve.localGeom E q)
  refine {
    B := Tuples p.val (Curve.localGeom E q)
    group := inferInstance
    module := tupleModule C (Tate.data E p).prime (Curve.localGeom E q)
    U := localU E p q ψ
    commute := ?_
    orbit := orbit E p q ψ cp
    compact := compact _
    divisible := U.divisible ((Reef.geometry.fibrous (spread E (QL q))).divide p.property.ne_zero)
    i := linearMap C (Tate.data E p).prime (Pt.act (A := E) (via q))
    inj := map_injective (p := p.val) (Pt.act_injective (A := E) (via q))
    equiv := equiv E p q C c χ
    first := first E p q C
    Z := ℤ_[q]
    ring := inferInstance
    residue := ZMod q
    field := inferInstance
    finite := inferInstance
    prime := (Nat.irreducible_iff_nat_prime q.val).mpr q.property
    uni := Bridge.uniform _
    ρ := PadicInt.toZMod
    kill := kill _
    size := Nat.card_zmod _
    L := hL.choose
    index := ?_
    chart := hL.choose_spec.2.some }
  · intro g x
    rw [tuple_root C (Tate.data E p).prime,tuple_root C (Tate.data E p).prime]
    exact commute _ _ _ _
  · have := hL.choose_spec.1
    infer_instance

def concrete :
    let C := (Tate.model p).C
    letI := tupleModule C (Tate.data E p).prime (Tate.Geom E)
    LocalChart C (globalU E p C (Tate.model p).complete χ) (loc q) (𝓝) q.val :=
  localChart E p q (Tate.model p).C (Tate.model p).complete χ lc

end Global
end Twist
end ECPoints.PadicChart

#print axioms ECPoints.PadicChart.Twist.local_index
#print axioms ECPoints.PadicChart.Twist.wild
#print axioms ECPoints.PadicChart.Twist.localChart
#print axioms ECPoints.PadicChart.Twist.concrete
