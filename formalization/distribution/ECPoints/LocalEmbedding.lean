import ECPoints.PrimeValue
import ECPoints.QuarticLocal

/-!
# Every number field admits a degree-one embedding away from any given finite set

We use the preceding prime-divisor lemma, not the prime number theorem.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace ECPoints.PrimeValue
open Polynomial PadicInt

variable {p : ℕ} [Fact p.Prime]

theorem lift {g : ℤ[X]} {n : ℤ}
    (hg : ((g.eval n:ℤ):ZMod p) = 0)
    (hd : ((g.derivative.eval n:ℤ):ZMod p) ≠ 0) :
    ∃ z : ℚ_[p], aeval z g = 0 := by
  let k := algebraMap ℤ ℤ_[p]
  have e (f : ℤ[X]) : toZMod ((f.map k).eval (k n)) = ((f.eval n:ℤ):ZMod p) := by
    rw [eval_map,eval₂_at_apply]
    simp [k]
  have a : ‖(g.map k).eval (k n)‖ < 1 := by rw [Example.small_iff,e]; exact hg
  have b : ‖(g.map k).derivative.eval (k n)‖ = 1 := by
    apply Example.unit_of_residue
    rwa [derivative_map,e]
  have h : ‖(g.map k).eval (k n)‖ < ‖(g.map k).derivative.eval (k n)‖ ^ 2 := by
    rwa [b,one_pow]
  obtain ⟨z,hz,_,_,_⟩ := hensels_lemma h
  refine ⟨algebraMap ℤ_[p] ℚ_[p] z,?_⟩
  have he : aeval z g = 0 := by rwa [aeval_def,eval₂_eq_eval_map]
  rw [aeval_algebraMap_apply,he,map_zero]

theorem denominator (h : (715:ZMod p) ≠ 0) :
    ∃ a t : ℤ, 1+715*a = (p:ℤ)*t ∧ (t:ZMod p) ≠ 0 := by
  let a := (-(715:ZMod p)⁻¹).val
  have ha : ((a:ℤ):ZMod p) = -(715:ZMod p)⁻¹ := by
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  have eq : (p:ℤ) ∣ 1+715*(a:ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [Int.cast_add,Int.cast_mul,ha,mul_neg]
    norm_num
    rw [mul_inv_cancel₀ h]
    simp
  obtain ⟨t,ht⟩ := eq
  by_cases he : (t:ZMod p) = 0
  · refine ⟨(a:ℤ)+p,t+715,?_,?_⟩
    · linear_combination ht
    · rw [Int.cast_add,he,zero_add]
      norm_cast at *
  · exact ⟨a,t,ht,he⟩

theorem padic (F : Type) [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    (m : ℤ) (hm : m ≠ 0) :
    ∃ (p : ℕ) (_ : Fact p.Prime), (m:ZMod p) ≠ 0 ∧ Nonempty (F →ₐ[ℚ] ℚ_[p]) := by
  let b := Field.powerBasisOfFiniteOfSeparable ℚ F
  let f := minpoly ℚ b.gen
  obtain ⟨p,g,n,d,hp,hn,hg,hd,hc,eq⟩ :=
    good_prime f (minpoly.natDegree_pos b.isIntegral_gen)
      (minpoly.irreducible b.isIntegral_gen).separable m hm
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨z,hz⟩ := lift hg hd
  have e : aeval z f = 0 := by
    rw [← aeval_map_algebraMap ℚ z g,eq,Polynomial.aeval_mul,aeval_C] at hz
    exact (mul_eq_zero.mp hz).resolve_left ((map_ne_zero (algebraMap ℚ ℚ_[p])).mpr (by exact_mod_cast hc))
  exact ⟨p,⟨hp⟩,hn,⟨b.lift z e⟩⟩

end ECPoints.PrimeValue
#print axioms ECPoints.PrimeValue.padic
