import Selmer.FibreMorphism
import Selmer.OldContinuousModel

/-!
# Old columns by specializing the actual contraction

When the matrix vanishes after a coefficient map, the specialized
inclusion of each basis element is a genuine cycle. This uses only
the chain identity. In particular the scalar map need not be onto.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 390000
namespace ECPoints.Global.Prime.Excision.Specialize
open Selmer Boundary ContinuousFibre Reduction Filter

variable {A R V W Γ S d : Type*} [CommRing A] [CommRing R]
  [AddCommGroup V] [Module A V] [AddCommGroup W] [Module R W] [Group Γ]
  {P : Sites Γ S} {N : Γ → Filter Γ} {O : ∀ v, P.D v → Filter (P.D v)}
  {L : Γ →* Module.End A V} {μ : Γ →* Module.End R W}
  {F : Diagram P L N O} {G : Diagram P μ N O}
  {φ : A →+* R} {q : V →+ W} (H : FibreMorphism.Data F G φ q)
  [Fintype d] [DecidableEq d] {Δ : Matrix d d A}
  {Z : Type*} [AddCommGroup Z] [Module A Z] {b : F.Y →ₗ[A] Z}
  (T : Contraction F.differential₀ F.differential₁ b (action Δ))
  (zero : Δ.map φ = 0)

include H zero in
theorem closed (x : d → A) : G.differential₁ (H.one (T.i₁ x)) = 0 := by
  rw [← H.comm₁]
  have e : F.differential₁ (T.i₁ x) = T.i₂ (action Δ x) := LinearMap.congr_fun T.incl x
  rw [e]
  have hz (i : d) : φ (action Δ x i) = 0 := by
    have h := RingHom.map_mulVec φ Δ x
    rw [zero,Matrix.zero_mulVec] at h
    exact h i
  have hx : ∑ j, (action Δ x j) • (Pi.single j 1 : d → A) = action Δ x := by
    simp_rw [← Pi.single_smul',smul_eq_mul,mul_one]
    exact Finset.univ_sum_single _
  rw [← hx,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_smul,H.two_smul,hz,zero_smul]

def columns : OldContinuous.Columns G d where
  col j := H.one (T.i₁ (Pi.single j 1))
  closed j := closed H T zero (Pi.single j 1)

theorem columns_global (g : Γ) (j : d) :
    (columns H T zero).global g j = q ((T.i₁ (Pi.single j 1)).val.1 g) := rfl

end ECPoints.Global.Prime.Excision.Specialize
#print axioms ECPoints.Global.Prime.Excision.Specialize.closed
#print axioms ECPoints.Global.Prime.Excision.Specialize.columns_global
