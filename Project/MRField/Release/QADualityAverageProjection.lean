import MRField.Release.QADualityRestriction
import MRField.Release.QADualityCyclotomic

/-!
# Extending semisimplicity to cyclotomic coefficients

Average a projection linear over the ground field by conjugating
it by the powers of the root of unity. It now respects the generator
and hence the full power basis, while its image and restriction to
the invariant subspace are unchanged.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 510000
namespace QADuality.Extension
open OAI.NumberTheory.Transcendence.Groups Finset
open scoped Classical
variable {k F G n : Type} [Field k] [Field F] [Algebra k F] [Monoid G]
    (b : PowerBasis k F) (m : ℕ)
    (u : Module.End k (n → F))
local notation "ζ" => b.gen
local notation "V" => (n → F)

def total : Module.End k (n → F) where
  toFun x := ∑ i ∈ range m, ζ^i • u ((ζ⁻¹)^i • x)
  map_add' x y := by simp only [smul_add,map_add,sum_add_distrib]
  map_smul' s x := by
    rw [RingHom.id_apply,Finset.smul_sum]
    apply sum_congr rfl
    intro i _
    rw [smul_comm ((ζ⁻¹)^i) s, map_smul,smul_comm (ζ^i) s]

private theorem cycle {M : Type} [AddCommGroup M] (f : ℕ → M) (eq : f m = f 0) :
    (∑ i ∈ range m, f (i+1)) = ∑ i ∈ range m, f i := by
  suffices (∑ i ∈ range m, f (i+1)) + f 0 = (∑ i ∈ range m, f i) + f 0 from add_right_cancel this
  rw [← sum_range_succ',sum_range_succ,eq]

local notation "S" => total b m u
variable (hz : b.gen ^ m = 1) (hn : b.gen ≠ 0)
include hz hn in
theorem at_root (v : V) : S (ζ • v) = ζ • S v := by
  let f := fun i : ℕ => ζ^i • u ((ζ⁻¹)^i • (ζ • v))
  have eq : f m = f 0 := by simp [f,inv_pow,hz]
  change (∑ i ∈ range m, f i) = ζ • ∑ i ∈ range m, ζ^i • u ((ζ⁻¹)^i • v)
  rw [← cycle m f eq,Finset.smul_sum]
  apply sum_congr rfl
  intro i _
  dsimp only [f]
  rw [pow_succ' ζ i,pow_succ ζ⁻¹ i,mul_smul,mul_smul,inv_smul_smul₀ hn]

include hz hn in
theorem at_scalar (a : F) (v : V) : S (a • v) = a • S v := by
  obtain ⟨f,rfl⟩ := b.exists_eq_aeval' a
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add,add_smul,map_add,hf,hg,add_smul]
  | monomial i c =>
    rw [Polynomial.aeval_monomial,mul_smul,mul_smul,algebraMap_smul,algebraMap_smul,map_smul]
    suffices h : S (ζ^i • v) = ζ^i • S v by rw [h]
    induction i with
    | zero => rw [pow_zero,one_smul,one_smul]
    | succ i ih => rw [pow_succ' ζ,mul_smul,mul_smul,at_root b m u hz hn,ih]

def average : Module.End F (n → F) where
  toFun v := (m : F)⁻¹ • S v
  map_add' x y := by rw [map_add,smul_add]
  map_smul' a x := by rw [RingHom.id_apply,at_scalar b m u hz hn,smul_comm]

local notation "J" => average b m u hz hn

theorem projection {W : Submodule F (n → F)} (h : LinearMap.IsProj W u) (hm : (m : F) ≠ 0) :
    LinearMap.IsProj W J := by
  constructor
  · intro v
    change (m : F)⁻¹ • (∑ i ∈ range m, ζ^i • u ((ζ⁻¹)^i • v)) ∈ W
    apply W.smul_mem
    apply W.sum_mem
    intro i _
    exact W.smul_mem _ (h.map_mem _)
  · intro v hv
    have he (i : ℕ) : ζ^i • u ((ζ⁻¹)^i • v) = v := by
      rw [h.map_id _ (W.smul_mem _ hv),inv_pow,smul_inv_smul₀ (pow_ne_zero i hn)]
    change (m : F)⁻¹ • (∑ i ∈ range m, ζ^i • u ((ζ⁻¹)^i • v)) = v
    simp only [he,sum_const,card_range,← Nat.cast_smul_eq_nsmul F,inv_smul_smul₀ hm]

theorem commutes (σ : Representation F G (n → F))
    (h : ∀ g v, u (σ g v) = σ g (u v)) (g : G) (v : V) : J (σ g v) = σ g (J v) := by
  change (m : F)⁻¹ • (∑ i ∈ range m, ζ^i • u ((ζ⁻¹)^i • σ g v)) =
    σ g ((m : F)⁻¹ • (∑ i ∈ range m, ζ^i • u ((ζ⁻¹)^i • v)))
  rw [map_smul,map_sum]
  apply congrArg
  apply sum_congr rfl
  intro i _
  rw [← map_smul (σ g) ((ζ⁻¹)^i) v,h,map_smul (σ g) (ζ^i)]

variable [Fintype n]
    (ρ : Representation k G (n → k)) (σ : Representation F G (n → F))
    (agree : ∀ (g : G) (x : n → k), σ g (algebraMap k F ∘ x) = algebraMap k F ∘ ρ g x)

include b m hz hn agree in
theorem semisimple (hm : (m : F) ≠ 0) (ss : ρ.IsSemisimpleRepresentation) :
    σ.IsSemisimpleRepresentation := by
  apply ssRep_iff_proj.mpr
  intro W hW
  obtain ⟨f,hf,hg⟩ := weak_projection ρ σ agree ss W hW
  exact ⟨_,projection b m f hz hn hf hm,commutes b m f hz hn σ hg⟩

end QADuality.Extension
#print axioms QADuality.Extension.at_scalar
#print axioms QADuality.Extension.projection
#print axioms QADuality.Extension.commutes
#print axioms QADuality.Extension.semisimple

