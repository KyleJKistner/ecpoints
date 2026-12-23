import MRField.Release.ScoutRealize
import MRField.Release.ScoutSemisimple
import MRField.Release.ScoutAbVar

/-!
# A concrete input for the §2 commutant calculation

Use a marking and a Lie projection, as in the OAI homological frame.
The exponential and homomorphism theorems only appear in the last step.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6200
namespace MRScout.Realize
open AlgebraicGeometry CategoryTheory Matrix OAI.NumberTheory.Transcendence Groups RSys MumfordTate
open scoped OAI.NumberTheory.Transcendence.MumfordTate
variable {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]
  {X : Sys K n} {G E : AGp (Sp K)} {M : MHS n}
local notation "qK" => Sp.pt (algebraMap K ℂ)
local notation "q₀" => Sp.pt (RingHom.id K)

theorem framed (m : G.Mark qK n) (p : E ⟶ G) (D : Module.Basis n K E.ratLie)
    (hm : X.HasMHS RI.hod M) (hf : M.F 0 = LinearMap.ker m.period)
    (hs : Function.Surjective (p.d q₀))
    (proj : ∀ v, p.d qK ((AGp.extendBasis qK D).equivFun.symm (X.P.val *ᵥ v)) = m.period v) :
    Chart X G qK M m.period := by
  refine ⟨hm,hf,?_,?_⟩
  · intro v
    constructor
    · intro hv
      obtain ⟨a,ha⟩ := m.rat.surjective ⟨v,hv⟩
      exact ⟨a,(m.period_rat a).trans (congrArg Subtype.val ha)⟩
    · rintro ⟨a,rfl⟩
      exact (m.period_rat a).symm ▸ (m.rat a).property
  · have eq (x : E.ratLie) :
        m.period ((X.P⁻¹).val *ᵥ (algebraMap K ℂ ∘ (D.equivFun x))) =
          G.extend qK (p.d q₀ x) := by
      have hex : algebraMap K ℂ ∘ (D.equivFun x) = (AGp.extendBasis qK D).equivFun (E.extend qK x) := by
        ext i
        rw [AGp.equivFun_extend, Sp.toRingHom_pt]
        rfl
      rw [← proj, mulVec_mulVec, Units.mul_inv, one_mulVec, hex,
        LinearEquiv.symm_apply_apply, AGp.d_extend]
    intro v
    constructor
    · rintro ⟨y,rfl⟩
      obtain ⟨x,rfl⟩ := hs y
      exact ⟨_,eq x⟩
    · rintro ⟨a,rfl⟩
      obtain ⟨x,rfl⟩ := D.equivFun.surjective a
      exact ⟨_,(eq x).symm⟩

variable {q : (Sp K).pt ℂ}
def betti (m : G.Mark q n) (k : Type) [Field k] [CharZero k] : Set (Matrix n n k) :=
  {T | ∃ f : G ⟶ G, ∃ R : Matrix n n ℚ, m.Rep m (f.d q) R ∧ T = R.map (algebraMap ℚ k)}

omit [DecidableEq n] in
theorem represented (m : G.Mark q n) (f : G ⟶ G) (R : Matrix n n ℚ)
    (d : ℕ) (hf : ∀ v, f.d q (m.period v) = d • m.period (R.map (algebraMap ℚ ℂ) *ᵥ v)) :
    m.Rep m (f.d q) (d • R) := by
  constructor
  intro v
  rw [← m.period_rat, hf, smul_mulVec, map_nsmul]
  have h : R.map (algebraMap ℚ ℂ) *ᵥ (fun i => (v i : ℂ)) =
      (fun i => ((R *ᵥ v) i : ℂ)) :=
    (funext ((algebraMap ℚ ℂ).map_mulVec R v)).symm
  rw [h,m.period_rat]
  rfl

omit [DecidableEq n] in
theorem clear (m : G.Mark q n) (f : G ⟶ G) (R : Matrix n n ℚ)
    (d : ℕ) (hd : 0 < d) (hf : m.Rep m (f.d q) (d • R))
    (k : Type) [Field k] [CharZero k] :
    R.map (algebraMap ℚ k) ∈ Submodule.span k (betti m k) := by
  have hd' : (d : k) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have he : (d • R).map (algebraMap ℚ k) = (d : k) • R.map (algebraMap ℚ k) := by
    ext i j
    change algebraMap ℚ k (d • R i j) = (d : k) * algebraMap ℚ k (R i j)
    rw [map_nsmul, nsmul_eq_mul]
  have h : (d • R).map (algebraMap ℚ k) ∈ Submodule.span k (betti m k) :=
    Submodule.subset_span ⟨f,_,hf,rfl⟩
  rw [he] at h
  exact (Submodule.smul_mem_iff _ hd').mp h

variable [AGp.ExpTheory] [AGp.HomTheory]
theorem span_betti (hc : X.ArithmeticComparison) (hg : G.AbVar) (m : G.Mark q n)
    (h : Chart X G q M m.period) (ℓ : Nat.Primes) {k : Type} [Field k] [CharZero k]
    [Algebra ℚ_[ℓ] k] [Algebra.IsAlgebraic ℚ_[ℓ] k] (A : Matrix n n k)
    (test : ∀ σ, A * (X.rhoAdic ℓ σ).val.map (algebraMap ℚ_[ℓ] k) =
      (X.rhoAdic ℓ σ).val.map (algebraMap ℚ_[ℓ] k) * A) :
    A ∈ Submodule.span k (betti m k) := by
  refine Submodule.span_le.mpr ?_ (Commutant.adic_span hc ℓ A test)
  rintro T ⟨R,hR,rfl⟩
  obtain ⟨d,hd,f,hf⟩ := geometric hg h hR
  exact clear m f R d hd (represented m f R d hf) k

end MRScout.Realize
#print axioms MRScout.Realize.framed
#print axioms MRScout.Realize.represented
#print axioms MRScout.Realize.clear
#print axioms MRScout.Realize.span_betti
