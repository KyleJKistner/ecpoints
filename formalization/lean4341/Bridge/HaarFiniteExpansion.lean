import Bridge.HaarFinitePresentSwitch
import Bridge.HaarFiniteTargets

/-!
# The group-ring presentation evaluated on the finite quotient

The exponents are the integer representatives of the switch coordinates.
Coefficient matrices are obtained by pointwise reduction. This gives the
global expansion used by the finite cancellation argument, at every
precision. Its mixed residue tests use the original prime-field coefficients.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 420000
set_option maxRecDepth 8900

namespace ECPoints.Conductor.HaarFinite

open ECPoints.Statement
open Selmer.SwitchRing Selmer.Difference
open scoped Classical Fin.CommRing

variable {p : Nat.Primes} {k d m l : ℕ} {I : Type}

local notation "K" => Coef.standard p.val k
local notation "N" => p.val ^ (k + 1)
local notation "Γ" => Selmer.SwitchRing.Switches I (N)

/-- The exponents are independent of the truncation depth. -/
def switchPowers {n : ℕ} (g : Selmer.SwitchRing.Switches I n) (i : I) : ℕ :=
  (g.toAdd i).val

section Scalar
variable {R : Type*} [CommRing R] {u : R} {n : ℕ} [NeZero n]

omit [NeZero n] in
private theorem power_mod (root : u ^ n = 1) (a : ℕ) : u ^ (a % n) = u ^ a := by
  calc
    _ = u ^ (a % n + n * (a / n)) := by rw [pow_add, pow_mul, root, one_pow, mul_one]
    _ = _ := by rw [Nat.mod_add_div]

theorem power_fin_sum (root : u ^ n = 1) (s : Finset I) (f : I → Fin n) :
    u ^ (∑ i ∈ s, f i).val = ∏ i ∈ s, u ^ (f i).val := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Fin.val_add, power_mod root, pow_add, ih]

variable [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem character_bits (root : u ^ (N) = 1) (b : I → Bool) (g : Γ) :
    Selmer.SwitchRing.character root (bitExponents p k b) g =
      row (u - 1) (switchPowers g) b := by
  change u ^ (∑ i, g.toAdd i * bitExponents p k b i).val = _
  rw [power_fin_sum root, row]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases hb : b i <;> simp [bitExponents, switchPowers, hb, add_sub_cancel]

theorem specialize_bits (root : u ^ (N) = 1) (b : I → Bool) (x : GroupRing R (Γ)) :
    specialize root (bitExponents p k b) x =
      ∑ g : Γ, row (u - 1) (switchPowers g) b * coeff x g := by
  change (∑ g, coeff x g * Selmer.SwitchRing.character root (bitExponents p k b) g) = _
  exact Finset.sum_congr rfl fun g _ => by rw [character_bits, mul_comm]

end Scalar

/-- All entries of a matrix pulled back at the same group element. -/
def switchCoeff {R S G : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (Δ : Matrix (Fin d) (Fin d) (GroupRing R G)) (g : G) :
    Matrix (Fin d) (Fin d) S := Matrix.of fun i j => f (coeff (Δ i j) g)

abbrev SwitchMatrix (p : Nat.Primes) (k d : ℕ) (I : Type) :=
  Matrix (Fin d) (Fin d)
    (GroupRing (CycloRing p k) (Selmer.SwitchRing.Switches I (p.val ^ (k + 1))))

/-- At finite precision, reduce each group-ring coefficient individually. -/
def finiteCoefficients (m : ℕ) (Δ : SwitchMatrix p k d I) (g : Γ) :
    Matrix (Fin d) (Fin d) (Coeff p k m) :=
  switchCoeff (Ideal.Quotient.mk (Ideal.span {piPow p k m})) Δ g

def residueCoefficients (Δ : SwitchMatrix p k d I) (g : Γ) : ResidualMatrix p d :=
  switchCoeff (K).C.ρ Δ g

theorem residueCoefficients_eq (hm : 0 < m) (Δ : SwitchMatrix p k d I) (g : Γ) :
    (finiteCoefficients m Δ g).map (finiteResidue p k hm) = residueCoefficients Δ g := by
  ext i j
  exact (K).C.residue_apply hm (coeff (Δ i j) g)

variable [Fintype I] [DecidableEq I]

theorem finite_specialize_bits (m : ℕ) (Δ : SwitchMatrix p k d I) (b : I → Bool) :
    (Δ.map (specialize (K).C.root (bitExponents p k b))).map
      (Ideal.Quotient.mk (Ideal.span {piPow p k m})) =
    switchEvaluation (finitePi p k m) (finiteCoefficients m Δ) switchPowers b := by
  ext i j
  rw [Matrix.map_apply, Matrix.map_apply, specialize_bits, map_sum, switchEvaluation,
    Matrix.sum_apply, finitePi_eq]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [Matrix.smul_apply, smul_eq_mul, finiteCoefficients, switchCoeff, Matrix.of_apply,
    map_mul, row, map_prod, map_pow, map_add, map_one]

/-- The exact expansion required in the cancellation criterion. -/
theorem quotient_switchEvaluation (m : ℕ) (Δ : SwitchMatrix p k d I) (b : I → Bool)
    (Y : SkewHerm p k d) (hY : Y.1 = Δ.map (specialize (K).C.root (bitExponents p k b))) :
    quotientEmbedding p k d m (skewHermQuot p k d m Y) =
      switchEvaluation (finitePi p k m) (finiteCoefficients m Δ) switchPowers b := by
  rw [quotientEmbedding_apply, reduce, hY]
  exact finite_specialize_bits m Δ b

/-- The only coefficient tests on this particular integral matrix.
There are no tests in dimension zero or at precision zero or one. -/
def ResidualTargets (m l : ℕ) (Δ : SwitchMatrix p k d I) : Prop :=
  ∀ t : Target d m, SupportsShape t.order l
    (residueCoefficients Δ) switchPowers (t.matrix p)

theorem elementaryArrays_of_switchMatrix (Δ : SwitchMatrix p k d I)
    (Y : (I → Bool) → SkewHerm p k d)
    (hY : ∀ b, (Y b).1 = Δ.map (specialize (K).C.root (bitExponents p k b)))
    (h : ResidualTargets m l Δ) :
    ElementaryArrays l (fun b => skewHermQuot p k d m (Y b)) := by
  apply elementaryArrays_of_target_embeddings l _ (finiteCoefficients m Δ) switchPowers
    (fun b => quotient_switchEvaluation m Δ b (Y b) (hY b))
  intro t
  simp only [residueCoefficients_eq]
  exact h t

open ECPoints.Global.RelativeVariety Matrix

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {odd : 3 ≤ p.val}
    {G : Type} [CommGroup G] [Fintype G]
    {ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1)))}
    {φ : (I → Bool) → MarkedExt G}

/-- Expose the particular integral coefficients for the arithmetic argument.
The matrix and its bit specializations are fixed before choosing a precision,
a number of columns or a target. -/
theorem SwitchPresentation.expanded (h : SwitchPresentation E odd ℓ φ d) :
    ∃ (Δ : SwitchMatrix p k d I) (Y : (I → Bool) → SkewHerm p k d),
      Δᴴ = -Δ ∧ Δ.map (Selmer.SwitchRing.residue (Γ) (K).C.ρ) = 0 ∧
      (∀ b, (Y b).1 = Δ.map (specialize (K).C.root (bitExponents p k b))) ∧
      (∀ b, dimension ℓ (family E p k odd ℓ) (φ b) = d) ∧
      ∀ m, let code := fun b => skewHermQuot p k d m (Y b)
           (∀ b, Presents ℓ (family E p k odd ℓ) (quotientCodes p k d m) (φ b) (code b)) ∧
           (∀ b, quotientEmbedding p k d m (code b) =
              switchEvaluation (finitePi p k m) (finiteCoefficients m Δ) switchPowers b) ∧
           ∀ l, ResidualTargets m l Δ →
             ∀ t : Target d m, RealizesShape t.below l code (t.matrix p) := by
  obtain ⟨Δ, sk, red, hy⟩ := h
  choose Y hY hdim hall using hy
  refine ⟨Δ, Y, sk, red, hY, hdim, fun m => ⟨?_, ?_, ?_⟩⟩
  · exact fun b => hall b m (quotientCodes p k d m)
  · exact fun b => quotient_switchEvaluation m Δ b (Y b) (hY b)
  · exact fun l hs => (elementaryArrays_iff_targets _ _).mp
      (elementaryArrays_of_switchMatrix Δ Y hY hs)

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.character_bits
#print axioms ECPoints.Conductor.HaarFinite.specialize_bits
#print axioms ECPoints.Conductor.HaarFinite.residueCoefficients_eq
#print axioms ECPoints.Conductor.HaarFinite.quotient_switchEvaluation

#print axioms ECPoints.Conductor.HaarFinite.elementaryArrays_of_switchMatrix
#print axioms ECPoints.Conductor.HaarFinite.SwitchPresentation.expanded
