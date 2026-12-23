import MRField.AtPlace
import MRField.SubgroupLaw

/-!
# Relative Frobenius counts from the degree-one counts of subfields

The sum is over base-field places, each with all possible changes of
its prolongation in the finite quotient. Adapted from the absolute
symmetrization in Arith/Prime/CyclicDensity.lean of OpenAI math
(25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0).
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

theorem below_one (h : K ≤ L) (hu : Clear L p) (w : FinPlace L) (hw : w ∈ ones L p) :
    w.comap (inclusion h).toRingHom ∈ ones K p := by
  obtain ⟨ι,hι⟩ := pPlace_surjective L p.val ⟨w,mem_pPlaces.mp (mem_filter.mp hw).1⟩
  have h' : finPlace L ι = w := congrArg Subtype.val hι
  subst w
  rw [comap_finPlace,one_at]
  have ht : localGal K ι = ⊤ := top_unique
    ((local_top hu hw).ge.trans (localGal_antitone ι h))
  rw [← localField_eq_bot,localField_eq_bot_iff,FinPlace.deg,
    (inertia_le_localGal_iff ..).mp (hu.below h ι),one_mul] at ht
  exact ht

def read (q : GK K →* G) (hu : Clear K p) (v : ↥(ones K p)) (x : G) :=
  x⁻¹ * q (globalFrob hu v) * x

def Corresponds (q : GK K →* G) (H : Subgroup G) (L : IntermediateField ℚ ℂ) :=
  K ≤ L ∧ ∀ σ : GK K, (σ : GQ) ∈ GK L ↔ q σ ∈ H

variable [Fintype G] {q : GK K →* G} {H : Subgroup G}

theorem count (h : Corresponds q H L) (sur : Function.Surjective q)
    (hu : Clear K p) (hu' : Clear L p) (a : ℝ) :
    (∑ v : ↥(ones K p), ∑ x : G, if read q hu v x ∈ H then a else 0) =
      Nat.card H * (((ones L p).card : ℝ) * a) := by
  choose f hf using sur
  have hv (v : ↥(ones K p)) (x : G) :
      (if read q hu v x ∈ H then a else 0) =
        ∑ w ∈ ones L p, if w = above L v (f x) then a else 0 := by
    have he := enters hu hu' v (f x)
    rw [h.2,map_mul,map_mul,map_inv,hf] at he
    change above L v (f x) ∈ ones L p ↔ read q hu v x ∈ H at he
    by_cases hk : read q hu v x ∈ H
    · simp [hk,he.mpr hk]
    · simp [hk,mt he.mp hk]
  simp_rw [hv]
  rw [show (∑ v : ↥(ones K p), ∑ x : G, ∑ w ∈ ones L p, if w = above L v (f x) then a else 0) =
    ∑ w ∈ ones L p, ∑ v : ↥(ones K p), ∑ x : G, if w = above L v (f x) then a else 0 from by
      simp_rw [fun v : ↥(ones K p) => sum_comm (s := univ) (t := ones L p)
        (f := fun x w => if w = above L v (f x) then a else 0)]
      exact sum_comm]
  rw [mul_left_comm,← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro w hw
  let v : ↥(ones K p) := ⟨_,below_one h.1 hu' w hw⟩
  rw [sum_eq_single_of_mem v (mem_univ _)]
  · obtain ⟨σ,hσ⟩ := covers h.1 w hw v rfl
    have ht (x : G) : w = above L v (f x) ↔ (q σ)⁻¹ * x ∈ H := by
      rw [← hσ,same hu' v σ (f x) (hσ.symm ▸ hw),h.2,map_mul,map_inv,hf]
    simp_rw [ht]
    have hm := Equiv.sum_comp (Equiv.mulLeft (q σ)⁻¹) (fun x => if x ∈ H then a else 0)
    refine Eq.trans (Eq.trans ?_ hm) ?_
    · apply sum_congr rfl
      intro x _
      have hu : (Equiv.mulLeft (q σ)⁻¹) x = (q σ)⁻¹ * x := rfl
      by_cases hh : (q σ)⁻¹ * x ∈ H <;> simp [hu,hh]
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact congrArg (fun d : ℕ => (d:ℝ)*a) (CyclicTests.card_members H)
  · intro t _ ht
    apply sum_eq_zero
    intro x _
    refine if_neg (fun he => ht ?_)
    apply Subtype.ext
    exact (below h.1 t (f x)).symm.trans
      (congrArg (fun u : FinPlace L => u.comap (inclusion h.1).toRingHom) he.symm)

end MRField.Frobenius
#print axioms MRField.Frobenius.count
