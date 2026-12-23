import MRField.RelativeCount
import MRField.ZetaTheta
import OAI.NumberTheory.Transcendence.Arith.Relative
import Mathlib.NumberTheory.NumberField.Discriminant.Different

/-!
# The subfield attached to a Frobenius test
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField.Frobenius
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open Prime.PIT Local IntermediateField Finset
open scoped Classical
variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
  {p : Nat.Primes} {G : Type} [Group G]

variable {M : IntermediateField ℚ ℂ} [NumberField M]
  {q : GK K →* G}
open NumberField

theorem intermediate (hq : IsLocallyConstant q) (H : Subgroup G) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ Corresponds q H L := by
  obtain ⟨E,hE,h,he⟩ := exists_GKrel_eq (H.comap q) (hq H)
  refine ⟨E,hE,h,fun σ => ?_⟩
  rw [← mem_GKrel,he]
  rfl

theorem between {H : Subgroup G} (hM : Corresponds q ⊥ M)
    (hL : Corresponds q H L) : L ≤ M := by
  apply (GKrel_le_iff hM.1).mp
  intro σ hσ
  exact (hL.2 σ).mpr (Subgroup.mem_bot.mp ((hM.2 σ).mp hσ) ▸ H.one_mem)

open ZetaPrime Real

theorem scale_eq (K : Type) [Field K] [NumberField K] :
    scale K = 1 + (Module.finrank ℚ K : ℝ) + log ((discr K).natAbs : ℝ) := by
  have h : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [scale,OAI.NumberTheory.RankCircuits.Zeta.d,OAI.NumberTheory.RankCircuits.rdLog,
    Nat.cast_natAbs,Int.cast_abs,mul_add,mul_one,mul_div_cancel₀ _ h,add_assoc]

theorem smaller (h : L ≤ M) : scale L ≤ scale M := by
  let := incAlg h
  have h₁ : Module.finrank ℚ L ≤ Module.finrank ℚ M :=
    LinearMap.finrank_le_finrank_of_injective (f := (inclusion h).toLinearMap) (inclusion h).injective
  have h₂ : (discr L).natAbs ≤ (discr M).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero _))
      (Int.natAbs_dvd_natAbs.mpr (discr_dvd_discr L M))
  have h₃ := Int.natAbs_pos.mpr (discr_ne_zero L)
  rw [scale_eq,scale_eq]
  gcongr

omit [NumberField K] [NumberField L] in
theorem inherit (h : K ≤ L) [IsTotallyComplex K] : IsTotallyComplex L := by
  let := incAlg h
  exact isTotallyComplex_of_algebra K L

end MRField.Frobenius
#print axioms MRField.Frobenius.intermediate
#print axioms MRField.Frobenius.smaller
