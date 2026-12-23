import MRField.SplitType
import OAI.NumberTheory.Transcendence.Arith.Local.PointedFrob

/-! # Splitting is detected by a single marked Frobenius, including after changing the marking -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical
namespace Auxiliary
open Local Place Finset IntermediateField Frobenius Ray Primes
variable {K M L : IntermediateField ℚ ℂ} [NumberField K] [NumberField M] [NumberField L]
  {n m : ℕ} [NeZero n] [NeZero m] {r : Nat.Primes}
open Primes.Cells Sites Euler Ray Symbols
variable {h : K ≤ L} {h' : K ≤ M} {s : Setup h m}
  {U X a : ℝ} {i j J : ℕ} {I : Type} [Fintype I] {t : I → FinPlace K}

open Prime.PIT
theorem split_decomposition (h : K ≤ L) [hn : (GKrel K L).Normal]
    (ι : qbar →+* Qpbar r) (hc : Clear L r)
    (hs : aboveOne (inc h) (finPlace K ι)) : decompAt K ι ≤ GKrel K L := by
  obtain ⟨v,hv,hd⟩ := hs
  have hw : v ∈ ones L r := by
    apply mem_filter.mpr
    exact ⟨mem_pPlaces.mpr (by rw [← FinPlace.resPrime_comap (inc h),hv,resPrime_finPlace]),hd⟩
  let w : ↥(ones L r) := ⟨v,hw⟩
  let κ := Frobenius.choose w
  have he : finPlace L κ = v := Frobenius.chosen w
  have he' : finPlace K ι = finPlace K κ := by rw [← hv,← he,comap_finPlace]
  obtain ⟨σ,hσ⟩ := exists_conjFrob he'
  have ht : localGal L κ = ⊤ := local_top hc (by rw [he];exact hw)
  intro g hg
  have hh : MulAut.conj σ g ∈ GKrel K L := by
    obtain ⟨t,ht'⟩ := (hσ.decomp g).mp hg
    rw [← ht']
    exact (mem_localGal L κ).mp (show t.val ∈ localGal L κ by rw [ht];trivial)
  have a := hn.conj_mem _ hh σ⁻¹
  simpa only [MulAut.conj_apply,inv_inv,← mul_assoc,inv_mul_cancel,one_mul,mul_inv_cancel_right,inv_mul_cancel_right] using a

theorem frob_splits_iff (h : K ≤ L) [hn : (GKrel K L).Normal]
    (ι : qbar →+* Qpbar r) (hc : Clear L r)
    (hd : (finPlace K ι).f = 1) {g : GK K} (hg : IsGeoFrobK K ι g) :
    aboveOne (inc h) (finPlace K ι) ↔ g ∈ GKrel K L := by
  refine ⟨fun hs => split_decomposition h ι hc hs hg.mem_decompAt,fun h₀ => ?_⟩
  refine ⟨finPlace L ι,comap_finPlace ι h,?_⟩
  rw [← resDeg_eq_f,hg.resDeg_eq h h₀,resDeg_eq_f,hd]

def primeElement (v : FinPlace K) (x : GK K) : Prop :=
  ∀ {q : Nat.Primes} (κ : qbar →+* Qpbar q), finPlace K κ = v →
    ∃ g : GK K, IsGeoFrobK K κ g ∧ ∃ (τ : GK K) (e : ℕ), x = MulAut.conj τ (g ^ e)

theorem primeElement.of_power {g : GK K} (ι : qbar →+* Qpbar r)
    (hg : IsGeoFrobK K ι g) (σ : GK K) (e : ℕ) :
    primeElement (finPlace K ι) ((σ⁻¹ * g * σ) ^ e) := by
  intro q κ hκ
  obtain ⟨τ,hτ⟩ := exists_conjFrob hκ.symm
  refine ⟨_,(hτ g).mp hg,σ⁻¹ * τ⁻¹,e,?_⟩
  rw [← map_pow (MulAut.conj τ),map_mul (MulAut.conj) σ⁻¹ τ⁻¹,MulAut.mul_apply,
    map_inv (MulAut.conj) τ,MulAut.inv_apply_self,map_pow]
  simp only [MulAut.conj_apply,inv_inv]

end Auxiliary
end MRField
#print axioms MRField.Auxiliary.frob_splits_iff
#print axioms MRField.Auxiliary.primeElement.of_power
