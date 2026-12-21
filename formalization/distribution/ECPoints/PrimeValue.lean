import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Localization.Integral
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A prime divisor of a polynomial value avoiding a prescribed integer

An elementary Schur argument, with an integral Bézout identity to
ensure a simple root after reducing a separable polynomial.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ECPoints.PrimeValue
open Polynomial IsLocalization
open scoped nonZeroDivisors

theorem schur (f : ℤ[X]) (hd : 0 < f.natDegree) (m : ℤ) (hm : m ≠ 0) :
    ∃ (p : ℕ) (n : ℤ), p.Prime ∧ (m:ZMod p) ≠ 0 ∧ ((f.eval n : ℤ) : ZMod p) = 0 := by
  obtain ⟨x,hx⟩ : ∃ x, f.eval x ≠ 0 := by
    by_contra h0
    have h (a : ℤ) : f.eval a = 0 := Classical.byContradiction fun ha => h0 ⟨a,ha⟩
    have hf : f = 0 := Polynomial.funext fun a => by rw [h,eval_zero]
    simp [hf] at hd
  let d := 3*m*f.eval x
  have hn : d ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) hm) hx
  obtain ⟨k,hk⟩ : ∃ k : ℤ, f.eval (x+d*k) ≠ f.eval x := by
    by_contra h0
    have h (a : ℤ) : f.eval (x+d*a) = f.eval x := Classical.byContradiction fun ha => h0 ⟨a,ha⟩
    have hf : f.comp (C x+C d*X) = C (f.eval x) := by
      apply Polynomial.funext
      intro y
      simp [eval_comp,h]
    have hh := congrArg natDegree hf
    rw [natDegree_comp,natDegree_C_add,natDegree_C_mul hn,
      natDegree_X,mul_one,natDegree_C] at hh
    omega
  let n := x+d*k
  obtain ⟨t,ht⟩ := sub_dvd_eval_sub n x f
  let b := 1+3*(m*k*t)
  have h : f.eval n = f.eval x*b := by
    unfold n d at ht
    unfold n d b
    linear_combination ht
  have hu : b.natAbs ≠ 1 := by
    intro he
    rcases Int.natAbs_eq_iff.mp he with e|e
    · apply hk
      rw [e,Nat.cast_one,mul_one] at h
      exact h
    · unfold b at e
      omega
  obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd hu
  have hv := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mpr (Int.natCast_dvd.mpr dv)
  haveI : Fact p.Prime := ⟨pr⟩
  refine ⟨p,n,pr,?_,?_⟩
  · intro e
    simp [b,e] at hv
  · rw [h,Int.cast_mul,hv,mul_zero]

theorem clear (f : ℚ[X]) :
    ∃ (F : ℤ[X]) (d : ℤ), d ≠ 0 ∧ F.map (algebraMap ℤ ℚ) = C (d:ℚ)*f := by
  obtain ⟨⟨d,hd⟩,h⟩ := integerNormalization_map_to_map ℤ⁰ f
  refine ⟨_,d,mem_nonZeroDivisors_iff_ne_zero.mp hd,h.trans ?_⟩
  change d • f = _
  rw [← Int.cast_smul_eq_zsmul ℚ d f,smul_eq_C_mul]

theorem bezout (f : ℚ[X]) (hf : f.Separable)
    {g : ℤ[X]} {d : ℤ} (hd : d ≠ 0) (e : g.map (algebraMap ℤ ℚ) = C (d:ℚ)*f) :
    ∃ (a b : ℤ[X]) (m : ℤ), m ≠ 0 ∧ a*g+b*g.derivative = C m := by
  obtain ⟨A,B,h⟩ := (separable_def f).mp hf
  obtain ⟨a,u,hu,ea⟩ := clear A
  obtain ⟨b,v,hv,eb⟩ := clear B
  refine ⟨C v*a,C u*b,u*v*d,mul_ne_zero (mul_ne_zero hu hv) hd,?_⟩
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_mul,
    Polynomial.map_mul,Polynomial.map_C,Polynomial.map_C,Polynomial.map_C,
    ← derivative_map,e,ea,eb,derivative_C_mul]
  have hi (n : ℤ) : algebraMap ℤ ℚ n = (n:ℚ) := rfl
  simp only [hi,Int.cast_mul,C_mul]
  linear_combination C (u:ℚ)*C (v:ℚ)*C (d:ℚ)*h


theorem good_prime (f : ℚ[X]) (h : 0 < f.natDegree) (hf : f.Separable)
    (M : ℤ) (hM : M ≠ 0) :
    ∃ (p : ℕ) (g : ℤ[X]) (n d : ℤ), p.Prime ∧ (M:ZMod p) ≠ 0 ∧
      ((g.eval n : ℤ):ZMod p) = 0 ∧ ((g.derivative.eval n : ℤ):ZMod p) ≠ 0 ∧
      d ≠ 0 ∧ g.map (algebraMap ℤ ℚ) = C (d:ℚ)*f := by
  obtain ⟨g,d,hd,e⟩ := clear f
  obtain ⟨a,b,m,hm,eq⟩ := bezout f hf hd e
  have deg : 0 < g.natDegree := by
    have t : 0 < (g.map (algebraMap ℤ ℚ)).natDegree := by
      rw [e,natDegree_C_mul (by exact_mod_cast hd : (d:ℚ) ≠ 0)]
      exact h
    exact t.trans_le natDegree_map_le
  obtain ⟨p,n,pr,hn,hg⟩ := schur g deg (M*m) (mul_ne_zero hM hm)
  haveI : Fact p.Prime := ⟨pr⟩
  rw [Int.cast_mul,ne_eq,mul_eq_zero,not_or] at hn
  refine ⟨p,g,n,d,pr,hn.1,hg,?_,hd,e⟩
  intro he
  apply hn.2
  have t := congrArg (fun f : ℤ[X] => ((f.eval n:ℤ):ZMod p)) eq
  simpa [hg,he] using t.symm

end ECPoints.PrimeValue
#print axioms ECPoints.PrimeValue.good_prime
