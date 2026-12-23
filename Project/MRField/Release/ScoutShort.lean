import MRField.Release.ScoutDigits
import MRField.Release.ScoutIntegral
import MRField.Release.ScoutRestrict

/-!
# The commutant using just one prime

The self-homomorphisms of the system preserve the Hodge filtration.
An integral multiple of each therefore gives an analytic endomorphism.
The same multiple commutes with Galois on one Tate module.
This descends it to the number field without a de Rham projection.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3600
namespace MRScout.OnePrime
open AlgebraicGeometry CategoryTheory Matrix OAI.NumberTheory.Transcendence
open Groups RSys MumfordTate Arith.Local AGp
open MRScout.Abelian MRScout.Fields MRScout.Periods MRScout.Realize
open scoped OAI.NumberTheory.Transcendence.MumfordTate
attribute [local instance] MRScout.Analytic.exponential

variable {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]
  {X : Sys K n} {M : MHS n} {R : Matrix n n ℚ} {G : AGp (Sp K)}
local notation "sK" => Sp.pt (algebraMap K ℂ)

theorem analytic (m : G.Mark sK n) (hh : X.HasMHS RI.hod M)
    (hk : M.F 0 = LinearMap.ker m.period) (hR : X.IsHom X (R.map (algebraMap ℚ ℂ))) :
    ∃ L : G.Lie sK →ₗ[ℂ] G.Lie sK, m.Rep m L R := by
  have stable := (hR.toMHS hh hh).map_F 0
  rw [hk] at stable
  obtain ⟨L,e⟩ := Adjoint.factor m.period
    (m.period.comp (R.map (algebraMap ℚ ℂ)).mulVecLin)
    (fun v hv => stable ⟨v,hv,rfl⟩)
  have hv (v) : L (m.period v) = m.period (R.map (algebraMap ℚ ℂ) *ᵥ v) :=
    LinearMap.congr_fun e v
  refine ⟨L,⟨fun v => ?_⟩⟩
  rw [← m.period_rat, hv]
  have h : R.map (algebraMap ℚ ℂ) *ᵥ (fun i => (v i : ℂ)) =
      (fun i => ((R *ᵥ v) i : ℂ)) :=
    (funext ((algebraMap ℚ ℂ).map_mulVec R v)).symm
  rw [h,m.period_rat]

theorem adic (hc : X.ArithmeticComparison) (ℓ : Nat.Primes) (g : GK K)
    (hR : X.IsHom X (R.map (algebraMap ℚ ℂ))) (d : ℕ) :
    (d • R).map (algebraMap ℚ ℚ_[ℓ]) * (X.rhoAdic ℓ g).val =
      (X.rhoAdic ℓ g).val * (d • R).map (algebraMap ℚ ℚ_[ℓ]) := by
  have eq : (X.rhoAdic ℓ g).val.map (stdEmb ℓ) = (X.rho ℓ g).val :=
    congrArg Units.val (hc.etale.map_rhoAdic ℓ g)
  have comp : ((d • R).map (algebraMap ℚ ℚ_[ℓ])).map (stdEmb ℓ) =
      d • R.map (algebraMap ℚ ℂ) := by
    ext i j
    change stdEmb ℓ (algebraMap ℚ ℚ_[ℓ] (d • R i j)) = d • algebraMap ℚ ℂ (R i j)
    simp
  suffices h : ((d • R).map (algebraMap ℚ ℚ_[ℓ]) * (X.rhoAdic ℓ g).val).map (stdEmb ℓ) =
      ((X.rhoAdic ℓ g).val * (d • R).map (algebraMap ℚ ℚ_[ℓ])).map (stdEmb ℓ) by
    ext i j
    exact (stdEmb ℓ).injective (congrArg (fun B => B i j) h)
  rw [Matrix.map_mul, Matrix.map_mul, eq, comp, smul_mul_assoc, mul_smul_comm]
  exact congrArg (d • ·) (hR.comm (.et ℓ g))

variable [NumberField K] {A : SAV.AbVar K}
omit [DecidableEq n] [NumberField K] in
theorem matrix (m : (group A).Mark sK n) (hi : m.Integral)
    {L : (group A).Lie sK →ₗ[ℂ] (group A).Lie sK} (hr : m.Rep m L R)
    (T : Digits.L A →+ Digits.L A) (ht : ∀ v, L v.val = (T v).val)
    (ℓ : Nat.Primes) (v : Digits.L A) :
    Digits.digits ℓ (m.int hi) (T v) =
      R.map (algebraMap ℚ ℚ_[ℓ]) *ᵥ Digits.digits ℓ (m.int hi) v := by
  let c (x : Digits.L A) : n → ℚ := fun j => (m.int hi).symm x j
  have ce (x : Digits.L A) : (m.rat (c x)).val = x.val := by
    have hx := congrArg Subtype.val ((m.int hi).apply_symm_apply x)
    rw [m.rat_apply]
    rw [m.int_apply] at hx
    simpa [c] using hx
  have eq : c (T v) = R *ᵥ c v := by
    apply m.rat.injective
    exact Subtype.ext (by rw [← hr.rat, ce, ce, ht])
  have he (x : Digits.L A) : Digits.digits ℓ (m.int hi) x = algebraMap ℚ ℚ_[ℓ] ∘ c x := by
    ext i
    simp [Digits.digits,c]
  rw [he, he, eq]
  exact funext ((algebraMap ℚ ℚ_[ℓ]).map_mulVec R (c v))

theorem span_short (A : SAV.AbVar K) (hc : X.ArithmeticComparison)
    (m : (group A).Mark sK n) (hi : m.Integral)
    (hh : X.HasMHS RI.hod M) (hk : M.F 0 = LinearMap.ker m.period)
    (ℓ : Nat.Primes) (h : Digits.Reads ℓ X (m.int hi))
    {k : Type} [Field k] [CharZero k] [Algebra ℚ_[ℓ] k] [Algebra.IsAlgebraic ℚ_[ℓ] k]
    (P : Matrix n n k)
    (test : ∀ σ, P * (X.rhoAdic ℓ σ).val.map (algebraMap ℚ_[ℓ] k) =
      (X.rhoAdic ℓ σ).val.map (algebraMap ℚ_[ℓ] k) * P) :
    P ∈ Submodule.span k (betti m k) := by
  refine Submodule.span_le.mpr ?_ (Commutant.adic_span hc ℓ P test)
  rintro _ ⟨R,hR,rfl⟩
  obtain ⟨L,hr⟩ := analytic m hh hk hR
  obtain ⟨d,hd,hL⟩ := AGp.exists_nsmul_maps_lattice (f := L) (fun _ hv => hr.latticeQ hv)
  let T : Digits.L A →+ Digits.L A :=
    (((d • L).restrictScalars ℤ).restrict hL).toAddMonoidHom
  have ht (v : Digits.L A) : (d • L) v.val = (T v).val := rfl
  suffices ok : ∃ f : group A ⟶ group A, f.d sK = d • L by
    obtain ⟨f,hf⟩ := ok
    exact Realize.clear m f R d hd (by rw [hf]; exact hr.nsmul d) k
  refine lift (abVar A) ℓ.property.one_lt (d • L) T ht ?_
  intro i hi' b v w e
  obtain ⟨g,hg⟩ := equiv A i hi'
  have hp : 0 < (ℓ : ℕ)^b := pow_pos ℓ.property.pos b
  apply (hg hp _ _).mp
  exact Digits.intertwine h g T _ (matrix m hi (hr.nsmul d) T ht ℓ)
    (adic hc ℓ g hR d) b v w ((hg hp v w).mpr e)

end MRScout.OnePrime
#print axioms MRScout.OnePrime.analytic
#print axioms MRScout.OnePrime.adic
#print axioms MRScout.OnePrime.matrix
#print axioms MRScout.OnePrime.span_short
