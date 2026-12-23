import MRField.Release.MRGeometry.Periods

/-! # Rational image of the projected de Rham frame

Pairing with invariant differentials is enough to recognize the
k-structure on Lie G. A linear left inverse on their images gives a
lift of every tangent vector. This avoids constructing a vector
extension of the abelian variety or choosing a compatible de Rham basis.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 7600
namespace MRGeometry.Periods
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open Groups AGp Geo Cell Module Matrix
variable {k : Type} [Field k] [CharZero k] {σ : k →+* ℂ} {G : AGp (Sp k)}
  {n : Type} [DecidableEq n] [Fintype n] [ExpTheory]
local notation "s" => Sp.pt σ
variable (m : G.Mark (Sp.pt σ) n) [PreconnectedSpace (G.pt (Sp.pt σ))]
    (r : (single G.alg).Frames σ 1 n) (hb : r.b = m.betti)
    [Geo.Comparison] [Frames.PeriodBC]

def projected (a : n → k) :=
  m.period (((glDual r.period)⁻¹).val *ᵥ (σ ∘ a))

include hb in
theorem projected_pair (hg : G.AbVar) (a : n → k) (ℓ : Dual k G.ratLie) :
    extendDual s ℓ (projected m r a) = σ (a ⬝ᵥ r.d.equivFun (G.invariantD ℓ)) := by
  rw [projected,← form_pair m r hb hg,form,← transpose_mulVec_dotProduct,
    ← glDual_val,mulVec_mulVec,Units.mul_inv,one_mulVec]
  simp only [dotProduct,Function.comp_apply,map_sum,map_mul]
  rfl

include hb in
theorem projected_defined (hg : G.AbVar) (a : n → k) :
    ∃ y, G.extend s y = projected m r a := by
  let D := Module.finBasis k G.ratLie
  let v := fun i => a ⬝ᵥ r.d.equivFun (G.invariantD (D.dualBasis i))
  refine ⟨D.equivFun.symm v,?_⟩
  apply (extendBasis s D).equivFun.injective
  funext i
  rw [equivFun_extend,LinearEquiv.apply_symm_apply,Sp.toRingHom_pt]
  have h := projected_pair m r hb hg a (D.dualBasis i)
  rw [dual_coord] at h
  exact h.symm

include hb in
theorem projected_onto [Geo.Extraction] (hg : G.AbVar) (y : G.ratLie) :
    ∃ a : n → k, projected m r a = G.extend s y := by
  obtain ⟨L,hL⟩ := G.invariantD.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (hg.injective_invariantD σ))
  let a : n → k := fun j => L (r.d j) y
  have he (ℓ : Dual k G.ratLie) : a ⬝ᵥ r.d.equivFun (G.invariantD ℓ) = ℓ y := by
    have eq : L (G.invariantD ℓ) = ℓ := LinearMap.congr_fun hL ℓ
    have hs := congrArg (fun x => L x y) (r.d.sum_repr (G.invariantD ℓ))
    rw [eq,map_sum,LinearMap.sum_apply] at hs
    rw [dotProduct_comm]
    simp only [dotProduct,map_smul,LinearMap.smul_apply,smul_eq_mul] at hs ⊢
    exact hs
  refine ⟨a,separate (fun ℓ => ?_)⟩
  rw [projected_pair m r hb hg,he,extendDual_extend,Sp.toRingHom_pt]

include hb in
theorem rational_image [Geo.Extraction] (hg : G.AbVar) (x : G.Lie s) :
    (∃ y, G.extend s y = x) ↔ ∃ a : n → k,
      m.period (((glDual r.period)⁻¹).val *ᵥ (σ ∘ a)) = x := by
  constructor
  · rintro ⟨y,rfl⟩
    exact projected_onto m r hb hg y
  · rintro ⟨a,rfl⟩
    exact projected_defined m r hb hg a

end MRGeometry.Periods
#print axioms MRGeometry.Periods.projected_pair
#print axioms MRGeometry.Periods.projected_defined
#print axioms MRGeometry.Periods.projected_onto
#print axioms MRGeometry.Periods.rational_image
