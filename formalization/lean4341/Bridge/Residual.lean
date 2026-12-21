import Bridge.SchemeTate
import Mathlib.RepresentationTheory.Irreducible
import OAI.NumberTheory.ShaAV.Statement.Points

/-!
# The residual representation on actual geometric p-torsion

Use the ordinary irreducibility of a representation over the prime field.
No assumption of a full image or a full matrix span is needed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

namespace ECPoints.Curve
open SAV Module OAI.NumberTheory.RankCircuits.XL North Reef

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)

def residual : Representation (ZMod p) GQ (Leaf p) where
  toFun g := Matrix.toLin' ((Tate.rep E p).bar.rho g)
  map_one' := by rw [map_one, Matrix.toLin'_one]; rfl
  map_mul' g h := by rw [map_mul, Matrix.toLin'_mul]; rfl

theorem geometric_action (g : GQ) (x : Leaf p) :
    Bridge.action (variety E) ℚ g ((schemeData E p).first x).val =
      ((schemeData E p).first (residual E p g x)).val := by
  apply (compare E).injective
  rw [compare_action]
  have he (v : Leaf p) :
      compare E ((schemeData E p).first v).val = ((Tate.data E p).first v).val :=
    congrArg Subtype.val ((residue E p).apply_symm_apply ((Tate.data E p).first v))
  rw [he,he]
  exact Tate.residual_action E p g x

theorem fixed_zero (hi : (residual E p).IsIrreducible)
    (x : Leaf p) (h : ∀ g, residual E p g x = x) : x = 0 := by
  by_contra hx
  let S : Subrepresentation (residual E p) := {
    toSubmodule := Submodule.span (ZMod p) {x}
    apply_mem_toSubmodule := by
      intro g y hy
      obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [map_smul,h g]
      exact Submodule.mem_span_singleton.mpr ⟨a,rfl⟩ }
  rcases hi.eq_bot_or_eq_top S with hS | hS
  · have hs : x ∈ S.toSubmodule := Submodule.subset_span (Set.mem_singleton _)
    rw [hS] at hs
    exact hx ((Submodule.mem_bot _).mp hs)
  · have h1 : finrank (ZMod p) S.toSubmodule = 1 := finrank_span_singleton hx
    rw [hS] at h1
    change finrank (ZMod p) (⊤ : Submodule (ZMod p) (Fin 2 → ZMod p)) = 1 at h1
    simp [finrank_top] at h1

theorem no_p_torsion (hi : (residual E p).IsIrreducible)
    (x : (variety E).Point ℚ) (hx : p.val • x = 0) : x = 0 := by
  let i := (variety E).map (toClosure ℚ ℚ)
  have hx' : i x ∈ (p.val : AddMonoid.End (geometric E)).ker := by
    exact AddMonoidHom.mem_ker.mpr
      ((AddMonoid.End.natCast_apply p.val (i x)).trans
        ((map_nsmul i p.val x).symm.trans ((congrArg i hx).trans (map_zero i))))
  obtain ⟨v,hv⟩ := (schemeData E p).first.surjective ⟨i x,hx'⟩
  have ht (g : GQ) : residual E p g v = v := by
    apply (schemeData E p).first.injective
    apply Subtype.ext
    rw [← geometric_action,hv]
    exact (variety E).act_toClosure g x
  rw [fixed_zero E p hi v ht,map_zero] at hv
  apply (variety E).map_injective (toClosure ℚ ℚ)
  rw [map_zero]
  exact (congrArg Subtype.val hv).symm

theorem no_rational_p_torsion (hi : (residual E p).IsIrreducible)
    (x : Pt (E.map (algebraMap ℚ ℚ))) (hx : p.val • x = 0) : x = 0 := by
  obtain ⟨x,rfl⟩ := (points E ℚ).surjective x
  have h : p.val • x = 0 := (points E ℚ).injective
    ((map_nsmul (points E ℚ) p.val x).trans (hx.trans (map_zero _).symm))
  rw [no_p_torsion E p hi _ h, map_zero]

end ECPoints.Curve

#print axioms ECPoints.Curve.geometric_action
#print axioms ECPoints.Curve.no_p_torsion
#print axioms ECPoints.Curve.no_rational_p_torsion
