import Bridge.CurveImage
import Selmer.FibreSubgroup

/-!
# Joint values for the residual representation of a rational elliptic curve

The joint-kernel assertion for a finite independent tuple of global classes
holds in both image branches. We first argue with cocycles. The full-image
case uses a central minus sign and the other uses averaging on the finite
linear image. The auxiliary abelian target is unrestricted.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

namespace ECPoints.Curve
open Selmer Selmer.Scalar SAV OAI.NumberTheory.RankCircuits.XL North Reef Gal
open ECPoints.ResidualImage
open scoped Topology

variable {A ι : Type*} [CommGroup A] [Fintype ι]

section Plane

variable {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]
local notation "k" => ZMod p
local notation "V" => (ZMod p × ZMod p)

/-- Group-level combination of the two restriction arguments. -/
private theorem plane_joint (ρ : G →* Plane k) (simple : Coprime.SimplePlane (linearAction ρ))
    (split : Coprime.SplitInvolution (linearAction ρ)) (odd : (2 : k) ≠ 0)
    (χ : G →* A) (X : G → ι → V)
    (cocycle : ∀ g h i, X (g*h) i = X g i + ρ g (X h i))
    (indep : ∀ a : ι → k, (∃ w, ∀ g, Translation.combine a X g = ρ g w - w) → a = 0) :
    Function.Surjective (fun u : (ρ.rangeRestrict.prod χ).ker => X u.val) := by
  let π := ρ.rangeRestrict
  let L := linearAction ρ.range.subtype
  have prime (a : k) : ∃ n : ℕ, (n : k) = a := ⟨a.val, ZMod.natCast_zmod_val _⟩
  have half : (2 : k)⁻¹ + 2⁻¹ = 1 := by rw [← two_mul, mul_inv_cancel₀ odd]
  by_cases hd : p ∣ Nat.card ρ.range
  · obtain ⟨s,_,hs⟩ := Scalar.sign_lift ρ (ResidualImage.full ρ simple hd) odd
    let U := (π.prod χ).ker
    have trivial (u : U) (v : V) : ρ u.val v = v := by
      have ht : π u.val = 1 := congrArg Prod.fst (MonoidHom.mem_ker.mp u.property)
      have hu : ρ u.val = 1 := congrArg Subtype.val ht
      rw [hu]
      rfl
    have central (g : G) : ∃ u : U, s * g = u.val * (g * s) := by
      have he : π (s*g) = π (g*s) := by
        apply Subtype.ext
        change ρ (s*g) = ρ (g*s)
        rw [map_mul, map_mul]
        apply LinearEquiv.ext
        intro v
        rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, hs, hs, map_neg]
      have hm : s * g * (g * s)⁻¹ ∈ U := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
        exact Prod.ext he (by change χ (s*g) = χ (g*s); rw [map_mul, map_mul, mul_comm])
      exact ⟨⟨_,hm⟩, (inv_mul_cancel_right _ _).symm⟩
    let W := Coprime.additiveImage prime (fun u : U => X u.val)
      (fun u v => Coprime.add_kernel L π χ X cocycle u v.val)
    have top : W = ⊤ := by
      apply Coprime.full (linearAction ρ) simple split half
      · intro g v hv
        obtain ⟨u,rfl⟩ := (show ∃ u : U, X u.val = v from hv)
        exact Coprime.conj_kernel (π.prod χ) (fun g => ρ g) X cocycle trivial u g
      · intro a ha
        exact Translation.restrict_independent U.subtype (linearAction ρ) X cocycle
          trivial s central hs half indep a (fun u => ha (X u.val) ⟨u,rfl⟩)
    intro y
    change y ∈ W
    rw [top]
    exact Submodule.mem_top
  · let _ : Finite ρ.range :=
      Finite.of_injective (fun x : ρ.range => (x.val : V → V))
        (fun _ _ h => Subtype.ext (LinearEquiv.ext (congrFun h)))
    let _ := Fintype.ofFinite ρ.range
    have order : (Fintype.card ρ.range : k) ≠ 0 := by
      rw [← Nat.card_eq_fintype_card, ne_eq, ZMod.natCast_eq_zero_iff]
      exact hd
    exact Coprime.joint_values L π χ X cocycle prime order ρ.rangeRestrict_surjective
      (simple_on_range ρ simple) (split_on_range ρ split) half indep

end Plane

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)

/-- The tuple of cocycles has all values on the joint kernel. Independence
is taken modulo global coboundaries, before restriction. -/
theorem residual_joint_values (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (χ : GQ →* A) (X : GQ → ι → Leaf p)
    (cocycle : ∀ g h i, X (g*h) i = X g i + residual E p g (X h i))
    (indep : ∀ a : ι → ZMod p,
      (∃ w, ∀ g, ∑ i, a i • X g i = residual E p g w - w) → a = 0)
    (y : ι → Leaf p) :
    ∃ u : GQ, residual E p u = 1 ∧ χ u = 1 ∧ X u = y := by
  let b := realCoordinates E p hp
  let ρ := plane E p b
  let Y (g : GQ) (i : ι) := b (X g i)
  have hc (g h : GQ) (i : ι) : Y (g*h) i = Y g i + ρ g (Y h i) := by
    dsimp only [Y,ρ]
    rw [cocycle, map_add, plane_apply, LinearEquiv.symm_apply_apply]
  have hi' (a : ι → ZMod p)
      (h : ∃ w, ∀ g, Translation.combine a Y g = ρ g w - w) : a = 0 := by
    obtain ⟨w,hw⟩ := h
    refine indep a ⟨b.symm w, fun g => b.injective ?_⟩
    rw [map_sum, map_sub, LinearEquiv.apply_symm_apply]
    simp only [map_smul]
    exact hw g
  obtain ⟨u,hu⟩ := plane_joint ρ (plane_simple E p b hi) (plane_split E p hp)
    (Frames.two_ne hp) χ Y hc hi' (fun i => b (y i))
  have h := MonoidHom.mem_ker.mp u.property
  have hρ : ρ.rangeRestrict u.val = 1 := congrArg Prod.fst h
  exact ⟨u.val,(plane_one_iff E p b u.val).mp (congrArg Subtype.val hρ),
    congrArg Prod.snd h, funext (fun i => b.injective (congrFun hu i))⟩

/-- The same tuple has every value above each specified joint-image element,
including when the abelian and linear factors are dependent. -/
theorem residual_joint_fibre (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (χ : GQ →* A) (X : GQ → ι → Leaf p)
    (cocycle : ∀ g h i, X (g*h) i = X g i + residual E p g (X h i))
    (indep : ∀ a : ι → ZMod p,
      (∃ w, ∀ g, ∑ i, a i • X g i = residual E p g w - w) → a = 0)
    (g : GQ) (y : ι → Leaf p) :
    ∃ h : GQ, residual E p h = residual E p g ∧ χ h = χ g ∧ X h = y := by
  obtain ⟨u,hu,ha,hx⟩ := residual_joint_values E p hp hi χ X cocycle indep (y - X g)
  refine ⟨u * g, by rw [map_mul,hu,one_mul], by rw [map_mul,ha,one_mul],?_⟩
  funext i
  rw [cocycle, hu, Module.End.one_apply, hx, Pi.sub_apply, sub_add_cancel]

/-- Joint image of the action on E[p] and the auxiliary abelian data. -/
abbrev joint (χ : GQ →* A) := (residual E p).asGroupHom.prod χ

/-- The action of the actual joint image on E[p]. -/
def jointAction (χ : GQ →* A) :
    (joint E p χ).range →* Module.End (ZMod p) (Leaf p) :=
  (Units.coeHom _).comp ((MonoidHom.fst _ _).comp (joint E p χ).range.subtype)

/-- Every abstract one-cocycle of the joint image is a coboundary. This
even allows an infinite abelian factor. -/
theorem residual_h1_joint (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (χ : GQ →* A) (x : (joint E p χ).range → Leaf p)
    (cocycle : ∀ j k, x (j*k) = x j + jointAction E p χ j (x k)) :
    ∃ w, ∀ j, x j = jointAction E p χ j w - w := by
  let q := (joint E p χ).rangeRestrict
  let X (g : GQ) (_ : Unit) := x (q g)
  have hc (g h : GQ) (i : Unit) : X (g*h) i = X g i + residual E p g (X h i) := by
    dsimp only [X]
    rw [map_mul, cocycle]
    rfl
  by_contra h
  have indep (a : Unit → ZMod p)
      (ha : ∃ w, ∀ g, ∑ i, a i • X g i = residual E p g w - w) : a = 0 := by
    obtain ⟨w,hw⟩ := ha
    funext i
    by_contra hn
    apply h
    refine ⟨(a i)⁻¹ • w, ?_⟩
    intro j
    obtain ⟨g,rfl⟩ := (joint E p χ).rangeRestrict_surjective j
    change x (q g) = residual E p g ((a i)⁻¹ • w) - (a i)⁻¹ • w
    have he : a i • x (q g) = residual E p g w - w := by
      simpa [X] using hw g
    rw [map_smul, ← smul_sub, ← he, inv_smul_smul₀ hn]
  obtain ⟨u,hu,ha,hx⟩ := residual_joint_values E p hp hi χ X hc indep (fun _ _ => 1)
  have hq : q u = 1 := by
    apply Subtype.ext
    exact Prod.ext (Units.ext hu) ha
  have hz : x 1 = 0 := by
    have he := cocycle 1 1
    rw [one_mul, map_one, Module.End.one_apply] at he
    exact add_left_cancel (he.symm.trans (add_zero _).symm)
  have he : x (q u) 0 = 1 := congrFun (congrFun hx ()) 0
  rw [hq,hz] at he
  exact zero_ne_one he

section Continuous
open Selmer.FibreSubgroup

private theorem cycle_mul {G V : Type*} [Group G] [AddCommGroup V] [Module (ZMod p) V]
    (L : G →* Module.End (ZMod p) V) (N : G → Filter G)
    (x : cycles L N) (g h : G) : x.val (g*h) = x.val g + L g (x.val h) := by
  have he := congrFun (congrFun (show Bar.d1 L x.val = 0 from x.property.2) g) h
  change L g (x.val h) - x.val (g*h) + x.val g = 0 at he
  rw [sub_add_eq_add_sub, sub_eq_zero, add_comm] at he
  exact he.symm

/-- Vanishing also expressed in the archive's first cohomology quotient,
for any choice of neighborhood filters on the joint image. -/
theorem joint_h1_subsingleton (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (χ : GQ →* A) (N : (joint E p χ).range → Filter (joint E p χ).range) :
    Subsingleton (H1 (jointAction E p χ) N) := by
  have hz (x : H1 (jointAction E p χ) N) : x = 0 := by
    obtain ⟨z,rfl⟩ := (boundaries (jointAction E p χ) N).mkQ_surjective x
    obtain ⟨w,hw⟩ := residual_h1_joint E p hp hi χ z.val (cycle_mul p _ N z)
    exact (class_zero z).mpr ⟨w,funext (fun j => (hw j).symm)⟩
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

/-- Continuous global cohomology of the residual Galois module E[p]. -/
abbrev residualH1 := H1 (residual E p) (𝓝)

/-- Evaluating a class at an element acting trivially on E[p] is independent
of the choice of its cocycle representative. -/
def residualEval (u : GQ) (hu : residual E p u = 1) :
    residualH1 E p →ₗ[ZMod p] Leaf p :=
  (boundaries (residual E p) (𝓝)).liftQ
    ((LinearMap.proj u).comp (cycles (residual E p) (𝓝)).subtype) (by
      rintro z ⟨w,hw⟩
      change z.val u = 0
      change Bar.d0 (residual E p) w = z.val at hw
      rw [← hw, Bar.d0, hu, Module.End.one_apply, sub_self])

theorem residualEval_mk (u : GQ) (hu : residual E p u = 1)
    (z : cycles (residual E p) (𝓝)) :
    residualEval E p u hu ((boundaries (residual E p) (𝓝)).mkQ z) = z.val u := rfl

/-- Given independent continuous cohomology classes, realize all prescribed
values on the common kernel of the residual action and any abelian factor. -/
theorem joint_values (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (χ : GQ →* A) (c : ι → residualH1 E p) (hc : LinearIndependent (ZMod p) c)
    (y : ι → Leaf p) :
    ∃ (u : GQ) (hu : residual E p u = 1), χ u = 1 ∧
      ∀ i, residualEval E p u hu (c i) = y i := by
  let B := boundaries (residual E p) (𝓝)
  choose z hz using fun i => B.mkQ_surjective (c i)
  let X (g : GQ) (i : ι) := (z i).val g
  have cocycle (g h : GQ) (i : ι) : X (g*h) i = X g i + residual E p g (X h i) :=
    cycle_mul p _ _ (z i) g h
  have indep (a : ι → ZMod p)
      (ha : ∃ w, ∀ g, ∑ i, a i • X g i = residual E p g w - w) : a = 0 := by
    obtain ⟨w,hw⟩ := ha
    have he : B.mkQ (∑ i, a i • z i) = 0 := by
      apply (class_zero _).mpr
      refine ⟨w,?_⟩
      funext g
      simp only [Bar.d0, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
        Pi.smul_apply]
      exact (hw g).symm
    rw [map_sum] at he
    simp only [map_smul,hz] at he
    exact funext (Fintype.linearIndependent_iff.mp hc a he)
  obtain ⟨u,hu,hχ,hx⟩ := residual_joint_values E p hp hi χ X cocycle indep y
  refine ⟨u,hu,hχ,fun i => ?_⟩
  rw [← hz i]
  exact congrFun hx i

/-- A single element realizes a prescribed tuple of actual geometric points
of E[p] while fixing E[p] pointwise and lying in the kernel of *every*
abelian quotient. In particular it works simultaneously at every cyclotomic
level. -/
theorem geometric_joint_values (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (c : ι → residualH1 E p) (hc : LinearIndependent (ZMod p) c)
    (y : ι → (p.val : AddMonoid.End (geometric E)).ker) :
    ∃ (u : GQ) (hu : residual E p u = 1),
      (∀ x : geometric E, p.val • x = 0 → Bridge.action (variety E) ℚ u x = x) ∧
      (∀ (B : Type*) [CommGroup B] (χ : GQ →* B), χ u = 1) ∧
      ∀ i, (schemeData E p).first (residualEval E p u hu (c i)) = y i := by
  obtain ⟨u,hu,ha,hx⟩ := joint_values E p hp hi Abelianization.of c hc
    (fun i => (schemeData E p).first.symm (y i))
  refine ⟨u,hu,(residual_one_iff E p u).mp hu,?_,?_⟩
  · intro B _ χ
    rw [← Abelianization.lift_apply_of χ u, ha, map_one]
  · intro i
    rw [hx, AddEquiv.apply_symm_apply]

end Continuous

end ECPoints.Curve

#print axioms ECPoints.Curve.residual_joint_values
#print axioms ECPoints.Curve.residual_joint_fibre
#print axioms ECPoints.Curve.residual_h1_joint
#print axioms ECPoints.Curve.joint_h1_subsingleton
#print axioms ECPoints.Curve.residualEval
#print axioms ECPoints.Curve.joint_values
#print axioms ECPoints.Curve.geometric_joint_values
