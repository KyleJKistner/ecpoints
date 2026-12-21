import Selmer.ArithInvIso
/-!
# Normalization at a prescribed local class

Residual agreement alone leaves a scalar ambiguity. A fixed class whose
reduction has invariant one determines the required unit correction. It
preserves all the residual invariants and is made before extracting the
matrix.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.MixedTrace.Data
open Boundary
variable {Γ S R : Type*} [CommRing R] [Group Γ] [Fintype S]
  {ω : Γ →* R} {N : Γ → Filter Γ} {A : Sites Γ S} {O : ∀ v, A.D v → Filter (A.D v)}
  (T : MixedTrace.Data A ω N O)

def rescaled (a : R) : MixedTrace.Data A ω N O where
  mul := T.mul
  lc := T.lc
  cont := T.cont
  inv v := a • T.inv v
  boundary v b hb := by rw [LinearMap.smul_apply,T.boundary v b hb,smul_zero]
  reciprocity z := by
    simp only [LinearMap.smul_apply,smul_eq_mul]
    rw [← Finset.mul_sum,T.reciprocity,mul_zero]

end Selmer.MixedTrace.Data

namespace Selmer.ArithInv
open Boundary ScalarRealization
variable {Γ S k : Type*} [Field k] [Group Γ] [Fintype S]
  {n : ℕ} {θ : ZMod n →+* k} {t : ZMod n} {ω : Γ →* ZMod n} {χ : Γ →* k}
  {N : Γ → Filter Γ} {A : Sites Γ S} {O : ∀ v, A.D v → Filter (A.D v)}
  {K : ∀ v, Conditions (χ.comp (A.loc v)) (O v)}
  {I : ∀ v, (K v).H2 →ₗ[k] k} {char : ∀ g, θ (ω g) = χ g}
  {T : MixedTrace.Data A ω N O}

theorem Matches.normalize (h : Matches (K := K) T char I) [NeZero n]
    (step : Step θ t) (v : S) (z : MixedTrace.cycles (ω.comp (A.loc v)) (O v))
    (one : I v ((K v).cls ⟨_,MixedTrace.reduce_cycle θ char v z⟩) = 1) :
    ∃ T' : MixedTrace.Data A ω N O, T'.inv v z = 1 ∧ Matches (K := K) T' char I := by
  have reduced : θ (T.inv v z) = 1 := (h v z).trans one
  have unit := step.unit (reduced.trans_ne one_ne_zero)
  obtain ⟨a,ha⟩ := unit.exists_left_inv
  have e : θ a = 1 := by
    have eq := congrArg θ ha
    rwa [map_mul,reduced,mul_one,map_one] at eq
  refine ⟨T.rescaled a,ha,?_⟩
  intro w b
  change θ (a * T.inv w b) = _
  rw [map_mul,e,one_mul,h w b]

end Selmer.ArithInv

#print axioms Selmer.ArithInv.Matches.normalize
