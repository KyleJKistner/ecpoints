import Bridge.HaarFiniteJetOrigin
import Bridge.HaarFiniteJetTest

/-!
# Recovering the scalar action on the residual kernel

The base action in the geometric comparison consists of a scalar prefix
times a matrix of constants. On the residual kernel the matrix is already
the identity. This follows from the given jet reduction and does not
require choosing coordinates for its reduction map.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6800
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite

open Selmer SwitchRing ResidualRows Translation DualNumber TrivSqZeroExt Matrix

variable {k : Type} {R B G Λ Γ I d J V : Type*}
  [Field k] [CommRing R] [Algebra k R]

theorem zero_of_error (τ : R →ₐ[k] k) (x : I → R)
    (hx : x ∈ RingHom.ker τ.toRingHom • (⊤ : Submodule R (I → R))) (i : I) :
    τ (x i) = 0 := by
  refine Submodule.smul_induction_on (p := fun z => τ (z i) = 0) hx ?_ ?_
  · intro a ha y _
    have h : τ a = 0 := RingHom.mem_ker.mp ha
    rw [Pi.smul_apply, smul_eq_mul, map_mul, h, zero_mul]
  · intro a b ha hb
    rw [Pi.add_apply, map_add, ha, hb, add_zero]

variable [Group G] [Fintype J] {n : ℕ} [NeZero n]
  {ν : G →* Selmer.SwitchRing.Switches J n} (T : JetTest k R d ν)

def JetTest.oldScalar (g : G) : R := («prefix» T.t T.sq T.order (ν g)).fst

theorem JetTest.oldScalar_residue (τ : R →ₐ[k] k) (g : G) : τ (T.oldScalar g) = 1 := by
  let φ := τ.toRingHom.comp (fstHom R R R).toRingHom
  refine prefix_residue T.t T.sq T.order φ ?_ (ν g)
  intro i
  have he := congrArg φ (T.sq i)
  rw [map_pow, pow_two, map_zero] at he
  exact (mul_eq_zero.mp he).elim id id

variable [CommRing B] [Fintype I] [DecidableEq I]

theorem scalar_matrix_identity (τ : R →ₐ[k] k) (ρ : B →+* k) (M : Matrix I I B) (g : G)
    (res : ∀ x, T.oldScalar g • (M.map ((algebraMap k R).comp ρ) *ᵥ x) - x ∈
      RingHom.ker τ.toRingHom • (⊤ : Submodule R (I → R))) :
    M.map ((algebraMap k R).comp ρ) = 1 := by
  have hM : M.map ρ = 1 := by
    apply Matrix.ext
    intro i j
    have h := zero_of_error τ _ (res (Pi.single j 1)) i
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single_one, Matrix.col_apply,
      Matrix.map_apply, RingHom.comp_apply, map_sub, map_mul, T.oldScalar_residue,
      one_mul, τ.commutes, sub_eq_zero] at h
    change ρ (M i j) = τ ((Pi.single j 1 : I → R) i) at h
    rw [Matrix.map_apply, Matrix.one_apply, h]
    by_cases hij : i = j <;> simp [hij]
  change (M.map ρ).map (algebraMap k R) = 1
  rw [hM, Matrix.map_one _ (map_zero _) (map_one _)]

variable [StarRing R] [StarRing k] [Group Λ] [Group Γ] [AddCommGroup V] [Module k V]
  {f : Form R (I → R)} {c : Frobenius.Cochain f Γ d}
  {f₀ : Form k V} {L : Λ →* Module.End k V}
  {π : Λ →* Γ} (red : JetReduction c π f₀ L) (e : V ≃ₗ[k] k × k)
  (r : G →* Λ) (a : G →* Matrix I I B) (ρ : B →+* k)
  (base : ∀ g x, c.L (π (r g)) x =
    («prefix» T.t T.sq T.order (ν g)).fst • ((a g).map ((algebraMap k R).comp ρ) *ᵥ x))

include red base in
theorem scalar_on_kernel (g : G) (hg : planeAction e L (r g) = 1) (x : I → R) :
    c.L (π (r g)) x = T.oldScalar g • x := by
  have hL (v : V) : L (r g) v = v := by
    apply e.injective
    rw [← planeAction_apply, hg, Module.End.one_apply]
  have hM : (a g).map ((algebraMap k R).comp ρ) = 1 := by
    apply scalar_matrix_identity T red.ρ ρ (a g) g
    intro y
    apply red.kernel
    change red.p ((«prefix» T.t T.sq T.order (ν g)).fst •
      ((a g).map ((algebraMap k R).comp ρ) *ᵥ y) - y) = 0
    rw [← base, map_sub, red.act, hL, sub_self]
  rw [base, hM, Matrix.one_mulVec]
  rfl

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.JetTest.oldScalar_residue
#print axioms ECPoints.Conductor.HaarFinite.scalar_matrix_identity
#print axioms ECPoints.Conductor.HaarFinite.scalar_on_kernel
