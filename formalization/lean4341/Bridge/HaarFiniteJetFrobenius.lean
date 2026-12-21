import Bridge.HaarFiniteJetColumn

/-!
# The last arguments of the archived Frobenius comparison

After supplying the geometric arguments of
`Selmer.SwitchRing.frobenius_of_realization`, its remaining inputs are
a nilpotence exponent and a high-degree condition on the *actual*
Frobenius target. Those inputs follow from the concrete prefix ring and
the comparison with the desired column value.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 370000
set_option maxRecDepth 8000

namespace ECPoints.Conductor.HaarFinite

open Selmer.SwitchRing Selmer.Difference ReadRing
open DualNumber TrivSqZeroExt
open scoped Classical Fin.CommRing Selmer.Pairing

variable {p : Nat.Primes} {k d j l : ℕ} {I R : Type} [CommRing R]
local notation "C₀" => PrefixRing p j l
local notation "K" => ZMod p.val
local notation "Q" => Fin j × Fin l
local notation "N" => p.val ^ (k + 1)
local notation "Γ" => Selmer.SwitchRing.Switches I (N)

theorem prefix_reduction_unique (τ : PrefixRing p j l →ₐ[ZMod p.val] ZMod p.val) :
    τ = augmentation (K) (Q) (j - 1) := by
  apply AlgHom.ext
  intro a
  induction a using ReadRing.induction_on (K) (Q) (j - 1) with
  | constant c =>
    rw [← prefix_algebraMap, τ.commutes, AlgHom.commutes]
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb]
  | mul a i ha =>
    have h : τ (variableAt (K) (Q) (j - 1) i) = 0 := by
      have he := congrArg τ (ReadRing.square (K) (Q) (j - 1) i)
      rw [map_mul, map_zero] at he
      exact (mul_eq_zero.mp he).elim id id
    rw [map_mul, map_mul, ha, h, augmentation_variable]

theorem prefix_reduction_units (τ : PrefixRing p j l →ₐ[ZMod p.val] ZMod p.val)
    (a : C₀) (ha : τ a ≠ 0) : IsUnit a := by
  rw [prefix_reduction_unique τ] at ha
  exact prefix_units a ha

/-- In the inverse convention, η is exactly the additive variation. -/
theorem jet_inverse {H : Type} [Group H]
    (ψ : I → Additive H →+ Fin (p.val ^ (k + 1))) (i : I) (g : H) :
    (Frame.Arithmetic.ν ψ g).toAdd i = -ψ i (.ofMul g) := rfl

variable [Fintype I] [DecidableEq I]

/-- The geometric argument may use a different reduction map at each
position. All algebra maps to the residue field agree on the prefix ring. -/
theorem jetPattern_of_frobenius (ρ : R →+* ZMod p.val)
    (A : Matrix (Fin d) (Fin d) (GroupRing R (Γ)))
    (u : Fin j × Fin l ↪ I) (r : Fin j × Fin l → ℕ) (V : ResidualMatrix p d)
    (τ : (Q) → (C₀) →ₐ[K] (K))
    (Z : (Q) → Matrix (Fin d) (Fin d) (C₀))
    (comparison : ∀ q n₀, RingHom.ker (τ q).toRingHom ^ (n₀ + 1) = ⊥ →
      (∀ a b, Z q a b ∈ RingHom.ker (τ q).toRingHom ^ n₀) →
      A.map (readAt ((algebraMap (C₀) (DualNumber (C₀))).comp
        ((algebraMap (K) (C₀)).comp ρ)) (jetSlot p u (earlier r q) q)
        (jetSlot_sq u (earlier r q) q) (jetSlot_order p k j l)) =
        Selmer.Pairing.deform 0 (Z q))
    (values : ∀ q, Z q = if oldColumn q ⊆ earlier r q then
        oldProduct p q • V.map (algebraMap (K) (C₀)) else 0) :
    JetPattern ρ A u r V := by
  intro q
  have he : Z q = jetTarget (earlier r q) q V :=
    (values q).trans (jetTarget_eq _ _ (earlier_fresh r q) V).symm
  rw [← he]
  apply comparison q (j - 1)
  · rw [prefix_reduction_unique (τ q)]
    exact prefix_nilpotent p j l
  · rw [prefix_reduction_unique (τ q), he]
    exact jetTarget_high (earlier r q) q (earlier_fresh r q) V

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.prefix_reduction_unique
#print axioms ECPoints.Conductor.HaarFinite.prefix_reduction_units
#print axioms ECPoints.Conductor.HaarFinite.jet_inverse
#print axioms ECPoints.Conductor.HaarFinite.jetPattern_of_frobenius
