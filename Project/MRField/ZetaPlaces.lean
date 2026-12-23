import MRField.ZetaHigher
import OAI.NumberTheory.Transcendence.Arith.Prime.PrimeIdeal

/-!
# Degree-one prime ideals in the von Mangoldt sum
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField.ZetaPrime
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Zeta
open NumberField Filter
open scoped Topology
variable (K : Type) [Field K] [NumberField K]

open OAI.NumberTheory.Transcendence.Arith
open Prime.PIT PNT Real

def overPlace {p : Nat.Primes} (j : Over K p) : OAI.NumberTheory.Transcendence.Arith.FinPlace K :=
  ⟨j.val,j.property.1,(show Pr K from ⟨p,j⟩).nz⟩

theorem below_place {p : Nat.Primes} (j : Over K p) :
    (overPlace K j).resPrime = p := by
  apply Subtype.ext
  change Ideal.absNorm (j.val.under ℤ) = _
  rw [← j.property.2.over,bp,Ideal.absNorm_span_natCast]
  simp

theorem coeff_one (p : Nat.Primes) :
    coeff K (p,1) = ((ones K p).card : ℝ) := by
  let W := Finset.univ.filter fun j : Over K p => degree K j = 1
  have he (j : Over K p) : contribution (degree K j) 1 = if degree K j = 1 then 1 else 0 := by
    by_cases h : degree K j = 1 <;> simp [contribution,Nat.dvd_one,h]
  have hc : W.card = (ones K p).card := by
    refine Finset.card_bij (fun j _ => overPlace K j) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_filter.mpr ⟨mem_pPlaces.mpr (congrArg Subtype.val (below_place K j)),
        (Finset.mem_filter.mp hj).2⟩
    · intro j _ l _ e
      exact Subtype.ext (congrArg (fun x : OAI.NumberTheory.Transcendence.Arith.FinPlace K => x.asIdeal) e)
    · intro v hv
      obtain ⟨hp,hd⟩ := Finset.mem_filter.mp hv
      have hb : bp p = v.asIdeal.under ℤ := by rw [v.under_int,mem_pPlaces.mp hp,bp]
      exact ⟨⟨v.asIdeal,v.isPrime,⟨hb⟩⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩,rfl⟩
  change ∑ j : Over K p, contribution (degree K j) 1 = _
  rw [← hc]
  simp only [he,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,W]

def theta (t : ℝ) := ∑ p ∈ primesLE t, ((ones K p).card : ℝ) * logp p

theorem single_eq (t : ℝ) : single K t = theta K t := by
  unfold single theta
  exact Finset.sum_congr rfl fun p _ => congrArg (· * logp p) (coeff_one K p)

end MRField.ZetaPrime
#print axioms MRField.ZetaPrime.single_eq
