import Bridge.Residual
import Bridge.Shear
import OAI.NumberTheory.RankCircuits.XL.EC.Cardinal
import OAI.NumberTheory.RankCircuits.XL.North.Eddy

/-!
# Residual image of a rational elliptic curve

Transport the Galois action on geometric p-torsion to the plane used by the
Selmer formalization. OpenAI's residual determinant, inertia and complex
conjugation computations supply the arithmetic inputs of the image dichotomy.
All conclusions below use the ordinary Mathlib irreducibility hypothesis.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

namespace ECPoints.Curve
open Selmer Selmer.Scalar SAV OAI.NumberTheory.RankCircuits.XL North Reef Gal
open ECPoints.ResidualImage
open scoped Matrix

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)

abbrev Coordinates (p : Nat.Primes) := Leaf p ≃ₗ[ZMod p] (ZMod p × ZMod p)

/-- Transport all linear automorphisms, including those outside the Galois image. -/
def planeTransport (b : Coordinates p) :
    (Module.End (ZMod p) (Leaf p))ˣ ≃* Plane (ZMod p) :=
  (Units.mapEquiv (b.conjAlgEquiv (ZMod p)).toMulEquiv).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)

/-- The representation in any plane coordinates. -/
def plane (b : Coordinates p) : GQ →* Plane (ZMod p) :=
  (planeTransport p b).toMonoidHom.comp (residual E p).asGroupHom

theorem plane_apply (b : Coordinates p) (g : GQ) (v : ZMod p × ZMod p) :
    plane E p b g v = b (residual E p g (b.symm v)) := rfl

theorem plane_card (b : Coordinates p) :
    Nat.card (plane E p b).range = Nat.card (residual E p).asGroupHom.range := by
  rw [plane, MonoidHom.range_comp]
  exact Subgroup.card_map_of_injective (planeTransport p b).injective

theorem plane_onto_iff (b : Coordinates p) :
    Function.Surjective (plane E p b) ↔ Function.Surjective (residual E p).asGroupHom := by
  constructor
  · intro h T
    obtain ⟨g,hg⟩ := h (planeTransport p b T)
    exact ⟨g, (planeTransport p b).injective hg⟩
  · intro h
    exact (planeTransport p b).surjective.comp h

theorem plane_simple (b : Coordinates p) (hi : (residual E p).IsIrreducible) :
    Coprime.SimplePlane (linearAction (plane E p b)) := by
  intro W stable
  let S : Subrepresentation (residual E p) := {
    toSubmodule := W.map b.symm.toLinearMap
    apply_mem_toSubmodule := by
      intro g y hy
      obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hy
      refine Submodule.mem_map.mpr ⟨plane E p b g v, stable g v hv, ?_⟩
      change b.symm (plane E p b g v) = residual E p g (b.symm v)
      rw [plane_apply, b.symm_apply_apply] }
  rcases hi.eq_bot_or_eq_top S with h | h
  · exact Or.inl <| (Submodule.map_eq_bot_iff (e := b.symm)).mp (congrArg
      Subrepresentation.toSubmodule h)
  · exact Or.inr <| (Submodule.map_eq_top_iff (e := b.symm)).mp (congrArg
      Subrepresentation.toSubmodule h)

theorem residual_det (g : GQ) :
    LinearMap.det (residual E p g) = (cycl₁ p g : ZMod p) := by
  change LinearMap.det (Matrix.toLin' ((Tate.rep E p).bar.rho g)) = _
  rw [LinearMap.det_toLin']
  exact GRes.det_rho _ _

theorem plane_det (b : Coordinates p) (g : GQ) :
    LinearEquiv.det (plane E p b g) = cycl₁ p g := by
  apply Units.ext
  rw [LinearEquiv.coe_det]
  exact (LinearMap.det_conj (residual E p g) b).trans (residual_det E p g)

theorem plane_det_onto (b : Coordinates p) :
    Function.Surjective (LinearEquiv.det.comp (plane E p b)) := by
  intro d
  obtain ⟨g,_,hg⟩ := cycl₁_onto_inertia p d
  exact ⟨loc p g, (plane_det E p b _).trans hg⟩

/-- The coordinates obtained by diagonalizing complex conjugation. -/
def realCoordinates (hp : 3 ≤ p.val) : Coordinates p :=
  let u := (EC.framedTilt hp (Tate.rep E p).bar).choose
  (Matrix.toLinearEquiv' u.val u.invertible).trans (LinearEquiv.finTwoArrow _ _)

/-- This split involution is the actual complex conjugation. -/
theorem plane_conj (hp : 3 ≤ p.val) (v : ZMod p × ZMod p) :
    plane E p (realCoordinates E p hp) conjInf v = (v.1,-v.2) := by
  let r := (Tate.rep E p).bar
  let u := (EC.framedTilt hp r).choose
  have hu : turn u (r.rho conjInf) = Frames.sign (ZMod p) :=
    (EC.framedTilt hp r).choose_spec
  obtain ⟨x,rfl⟩ := (realCoordinates E p hp).surjective v
  rw [plane_apply, LinearEquiv.symm_apply_apply]
  let f := LinearEquiv.finTwoArrow (ZMod p) (ZMod p)
  change f (u.val *ᵥ r.rho conjInf *ᵥ x) =
    ((f (u.val *ᵥ x)).1, -(f (u.val *ᵥ x)).2)
  rw [Matrix.mulVec_mulVec, (turn_eq ..).mp hu, ← Matrix.mulVec_mulVec]
  generalize u.val *ᵥ x = y
  simp [f, Frames.sign, dotProduct, Fin.sum_univ_two]

theorem plane_split (hp : 3 ≤ p.val) :
    Coprime.SplitInvolution (linearAction (plane E p (realCoordinates E p hp))) :=
  ⟨conjInf, plane_conj E p hp⟩

/-- The full-image branch needs no hypothesis at infinity. It also applies at two. -/
theorem residual_full (hi : (residual E p).IsIrreducible)
    (hd : p.val ∣ Nat.card (residual E p).asGroupHom.range) :
    Function.Surjective (residual E p).asGroupHom := by
  let b : Coordinates p := LinearEquiv.finTwoArrow _ _
  exact (plane_onto_iff E p b).mp (ResidualImage.surjective (plane E p b)
    (plane_simple E p b hi) (by rw [plane_card]; exact hd) (plane_det_onto E p b))

/-- A silent Galois element fixes no nonzero point of geometric p-torsion. -/
def Silent (g : GQ) : Prop :=
  ∀ x : geometric E, p.val • x = 0 → Bridge.action (variety E) ℚ g x = x → x = 0

theorem residual_silent_iff (g : GQ) :
    Silent E p g ↔ ∀ v : Leaf p, residual E p g v = v → v = 0 := by
  let f := (schemeData E p).first
  constructor
  · intro h v hv
    have hx : p.val • (f v).val = 0 :=
      (AddMonoid.End.natCast_apply p.val _).symm.trans
        (AddMonoidHom.mem_ker.mp (f v).property)
    apply f.injective
    rw [map_zero]
    exact Subtype.ext (h _ hx (by rw [geometric_action, hv]))
  · intro h x hx hg
    have hx' : x ∈ (p.val : AddMonoid.End (geometric E)).ker :=
      AddMonoidHom.mem_ker.mpr ((AddMonoid.End.natCast_apply p.val x).trans hx)
    obtain ⟨v,hv⟩ := f.surjective ⟨x,hx'⟩
    have hv' : residual E p g v = v := by
      apply f.injective
      apply Subtype.ext
      rw [← geometric_action,hv]
      exact hg
    rw [h v hv', map_zero] at hv
    exact (congrArg Subtype.val hv).symm

theorem plane_silent_iff (b : Coordinates p) (g : GQ) :
    Silent E p g ↔ ∀ v : ZMod p × ZMod p, plane E p b g v = v → v = 0 := by
  rw [residual_silent_iff]
  constructor
  · intro h v hv
    obtain ⟨x,rfl⟩ := b.surjective v
    rw [plane_apply, LinearEquiv.symm_apply_apply] at hv
    rw [h x (b.injective hv), map_zero]
  · intro h v hv
    apply b.injective
    rw [map_zero]
    exact h (b v) (by rw [plane_apply, LinearEquiv.symm_apply_apply, hv])

theorem plane_one_iff (b : Coordinates p) (g : GQ) :
    plane E p b g = 1 ↔ residual E p g = 1 := by
  change planeTransport p b ((residual E p).asGroupHom g) = 1 ↔ _
  rw [map_eq_one_iff _ (planeTransport p b).injective]
  exact ⟨congrArg Units.val, fun h => Units.ext h⟩

theorem residual_one_iff (g : GQ) :
    residual E p g = 1 ↔
    ∀ x : geometric E, p.val • x = 0 → Bridge.action (variety E) ℚ g x = x := by
  let f := (schemeData E p).first
  constructor
  · intro h x hx
    have hx' : x ∈ (p.val : AddMonoid.End (geometric E)).ker :=
      AddMonoidHom.mem_ker.mpr ((AddMonoid.End.natCast_apply p.val x).trans hx)
    obtain ⟨v,hv⟩ := f.surjective ⟨x,hx'⟩
    have hh := geometric_action E p g v
    rw [h] at hh
    change Bridge.action (variety E) ℚ g (f v).val = (f v).val at hh
    rw [hv] at hh
    exact hh
  · intro h
    apply LinearMap.ext
    intro v
    have hx : p.val • (f v).val = 0 :=
      (AddMonoid.End.natCast_apply p.val _).symm.trans
        (AddMonoidHom.mem_ker.mp (f v).property)
    apply f.injective
    exact Subtype.ext ((geometric_action E p g v).symm.trans (h _ hx))

/-- Residual-image alternatives for E over ℚ, with no basis or matrix
hypothesis. In the coprime branch silence is exactly nonidentity on E[p]
among the elements fixing the p-th roots of unity. -/
theorem residual_dichotomy (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible) :
    Function.Surjective (residual E p).asGroupHom ∨
    (¬ p.val ∣ Nat.card (residual E p).asGroupHom.range) ∧
    (∀ g : GQ, cycl₁ p g = 1 → (Silent E p g ↔ residual E p g ≠ 1)) ∧
    (∃ g : GQ, cycl₁ p g = 1 ∧ Silent E p g) := by
  let b := realCoordinates E p hp
  let ρ := plane E p b
  rcases image_dichotomy ρ (plane_simple E p b hi) (plane_det_onto E p b)
      (plane_split E p hp) (Frames.two_ne hp) with h | ⟨hd, hall, ⟨T,hT,hv⟩⟩
  · exact Or.inl ((plane_onto_iff E p b).mp h)
  right
  refine ⟨by rw [← plane_card E p b]; exact hd, ?_, ?_⟩
  · intro g hg
    let t : ρ.range := ⟨ρ g, g, rfl⟩
    have ht : t = 1 ↔ residual E p g = 1 :=
      (Subtype.ext_iff.trans (plane_one_iff E p b g))
    exact (plane_silent_iff E p b g).trans
      ((hall t ((plane_det E p b g).trans hg)).trans (not_congr ht))
  · obtain ⟨g,hg⟩ := T.property
    refine ⟨g,(plane_det E p b g).symm.trans ?_,(plane_silent_iff E p b g).mpr ?_⟩
    · change LinearEquiv.det (ρ g) = 1
      rw [hg]
      exact hT
    · change ∀ v, ρ g v = v → v = 0
      rw [hg]
      exact hv

/-- Ordinary irreducibility suffices for the scalar endomorphism property,
in either branch of the dichotomy. -/
theorem residual_scalar (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (D : Module.End (ZMod p) (Leaf p))
    (commutes : ∀ g v, D (residual E p g v) = residual E p g (D v)) :
    ∃ a : ZMod p, ∀ v, D v = a • v := by
  let b := realCoordinates E p hp
  have half : (2 : ZMod p)⁻¹ + 2⁻¹ = 1 := by
    rw [← two_mul, mul_inv_cancel₀ (Frames.two_ne hp)]
  have commutes' (g : GQ) (v : ZMod p × ZMod p) :
      b.conj D (plane E p b g v) = plane E p b g (b.conj D v) := by
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.conj_apply_apply, plane_apply, plane_apply,
      LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, commutes]
  obtain ⟨a, ha⟩ := Coprime.equivariant_scalar (linearAction (plane E p b))
    (plane_simple E p b hi) (plane_split E p hp) half (b.conj D) commutes'
  refine ⟨a, fun v => b.injective ?_⟩
  rw [map_smul, ← ha, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]

/-- Complex conjugation has a nontrivial commutator on the residual space. -/
theorem residual_commutator (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible) :
    ∃ g : GQ, residual E p (Scalar.comm conjInf g) ≠ 1 := by
  by_contra! h
  have central (g : GQ) : residual E p (conjInf * g) = residual E p (g * conjInf) := by
    have he := h g
    rw [Scalar.comm, mul_assoc _ conjInf⁻¹ g⁻¹, ← mul_inv_rev] at he
    apply_fun (fun f => f * residual E p (g * conjInf)) at he
    rwa [← map_mul, inv_mul_cancel_right, one_mul] at he
  have commutes (g : GQ) (v : Leaf p) :
      residual E p conjInf (residual E p g v) = residual E p g (residual E p conjInf v) := by
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, central]
  obtain ⟨a, ha⟩ := residual_scalar E p hp hi _ commutes
  have hs (v : ZMod p × ZMod p) : (v.1,-v.2) = a • v := by
    rw [← plane_conj E p hp, plane_apply, ha, map_smul, LinearEquiv.apply_symm_apply]
  have h₁ : (1 : ZMod p) = a := by simpa using congrArg Prod.fst (hs (1,0))
  have h₂ : -(1 : ZMod p) = a := by simpa using congrArg Prod.snd (hs (0,1))
  exact Frames.two_ne hp (by rw [← one_add_one_eq_two]; exact
    neg_eq_iff_add_eq_zero.mp (h₂.trans h₁.symm))

/-- A single silent element in the derived subgroup works for *every*
abelian quotient simultaneously, including every cyclotomic level. -/
theorem silent_derived (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible) :
    ∃ s ∈ Scalar.derived GQ, Silent E p s := by
  let b := realCoordinates E p hp
  let ρ := plane E p b
  have simple := plane_simple E p b hi
  by_cases hd : p.val ∣ Nat.card ρ.range
  · obtain ⟨s,hs,hv⟩ := Scalar.sign_lift ρ (ResidualImage.full ρ simple hd) (Frames.two_ne hp)
    refine ⟨s,hs,(plane_silent_iff E p b s).mpr ?_⟩
    intro v he
    have hz : (2 : ZMod p) • v = 0 := by
      rw [two_smul]
      exact neg_eq_iff_add_eq_zero.mp ((hv v).symm.trans he)
    exact (smul_eq_zero.mp hz).resolve_left (Frames.two_ne hp)
  · obtain ⟨g,hg⟩ := residual_commutator E p hp hi
    let s := Scalar.comm conjInf g
    have hs : s ∈ Scalar.derived GQ := Scalar.comm_mem _ _
    have hdet : LinearEquiv.det (ρ s) = 1 :=
      (plane_det E p b s).trans (Scalar.fixes_abelian hs (cycl₁ p))
    have hne : ρ s ≠ 1 := mt (plane_one_iff E p b s).mp hg
    have h := (coprime_branch ρ simple hd (plane_split E p hp) (Frames.two_ne hp)).1
      ⟨ρ s, s, rfl⟩ hdet
    exact ⟨s,hs,(plane_silent_iff E p b s).mpr (h.mpr (fun he => hne (congrArg Subtype.val he)))⟩

/-- One witness simultaneously fixes every abelian quotient and every
prime-power root of unity, with no prescribed bound on the exponent. -/
theorem silent_abelian (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible) :
    ∃ s : GQ, Silent E p s ∧
      (∀ (A : Type*) [CommGroup A] (χ : GQ →* A), χ s = 1) ∧
      (∀ (q : Nat.Primes) (n : ℕ) (x : QB), x ^ (q.val ^ n) = 1 → s x = x) := by
  obtain ⟨s,hs,h⟩ := silent_derived E p hp hi
  refine ⟨s,h,fun _ _ χ => Scalar.fixes_abelian hs χ,?_⟩
  intro q n x hx
  have h₁ := cycl_pow q (1 : GQ) hx
  rw [map_one] at h₁
  rw [cycl_pow q s hx, Scalar.fixes_abelian hs (cycl q)]
  exact h₁.symm

/-- The coprime width test can be used without a separate proof of failure
of surjectivity. Both sides of the test refer to actual geometric points. -/
theorem coprime_silent_iff (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (hd : ¬ p.val ∣ Nat.card (residual E p).asGroupHom.range)
    (g : GQ) (hg : cycl₁ p g = 1) :
    Silent E p g ↔
      ∃ x : geometric E, p.val • x = 0 ∧ Bridge.action (variety E) ℚ g x ≠ x := by
  let b := realCoordinates E p hp
  let ρ := plane E p b
  have order : ¬ p.val ∣ Nat.card ρ.range := by
    rw [plane_card]
    exact hd
  have h := (coprime_branch ρ (plane_simple E p b hi) order (plane_split E p hp)
    (Frames.two_ne hp)).1 ⟨ρ g,g,rfl⟩ ((plane_det E p b g).trans hg)
  have ht : (⟨ρ g,g,rfl⟩ : ρ.range) = 1 ↔ residual E p g = 1 :=
    Subtype.ext_iff.trans (plane_one_iff E p b g)
  rw [plane_silent_iff E p b, h, ne_eq, ht, residual_one_iff]
  push Not
  rfl

end ECPoints.Curve

#print axioms ECPoints.Curve.plane_simple
#print axioms ECPoints.Curve.plane_det_onto
#print axioms ECPoints.Curve.plane_conj
#print axioms ECPoints.Curve.residual_full
#print axioms ECPoints.Curve.residual_one_iff
#print axioms ECPoints.Curve.residual_dichotomy
#print axioms ECPoints.Curve.residual_scalar
#print axioms ECPoints.Curve.residual_commutator
#print axioms ECPoints.Curve.silent_derived
#print axioms ECPoints.Curve.silent_abelian
#print axioms ECPoints.Curve.coprime_silent_iff
