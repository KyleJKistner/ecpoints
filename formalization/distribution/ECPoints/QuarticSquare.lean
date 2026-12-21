import ECPoints.QuarticLocal

/-!
# Testing two square classes in the quartic field

If an element is a rational number times a square, the product of two
images in the same local field is a square. Two embeddings at 5 give
the two independent obstructions needed for the two marked points.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ECPoints.Example
open PadicInt

variable {L : Type*} [Field L]

def SimpleSquare (x : L) := ∃ q : ℚ, ∃ y : L, x = (q:L)*y^2

theorem simple_rat (q : ℚ) : SimpleSquare (q:L) := ⟨q,1,by simp⟩
theorem simple_zero : SimpleSquare (0:L) := ⟨0,0,by simp⟩
theorem simple_sq (x : L) : SimpleSquare (x^2) := ⟨1,x,by simp⟩

variable [CharZero L]
theorem SimpleSquare.mul {a b : L} (ha : SimpleSquare a) (hb : SimpleSquare b) :
    SimpleSquare (a*b) := by
  obtain ⟨q,u,rfl⟩ := ha
  obtain ⟨r,v,rfl⟩ := hb
  exact ⟨q*r,u*v,by push_cast; ring⟩

theorem SimpleSquare.div {a b : L} (ha : SimpleSquare a) (hb : SimpleSquare b) :
    SimpleSquare (a/b) := by
  obtain ⟨q,u,rfl⟩ := ha
  obtain ⟨r,v,rfl⟩ := hb
  exact ⟨q/r,u/v,by push_cast; rw [div_pow,div_mul_div_comm]⟩

theorem local_obstruction {F : Type} [Field F] [CharZero F] (a : F) (f g : F →ₐ[ℚ] ℚ_[5]) (u : ℤ_[5])
    (hu : (u:ℚ_[5]) = f a * g a) (res : ∀ x : ZMod 5, x^2 ≠ toZMod u) :
    ¬ SimpleSquare a := by
  rintro ⟨q,b,rfl⟩
  let t : ℚ_[5] := q * f b * g b
  have e : t^2 = (u:ℚ_[5]) := by
    rw [hu,map_mul,map_mul,map_ratCast,map_ratCast,map_pow,map_pow]
    unfold t; ring
  have ii : IsIntegral ℤ_[5] (t^2) := by
    rw [e,← PadicInt.algebraMap_apply]
    exact isIntegral_algebraMap
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (by decide) ii
  have he : z^2 = u := PadicInt.ext (by rw [coe_pow,← PadicInt.algebraMap_apply,hz,e])
  apply res (toZMod z)
  rw [← map_pow,he]

theorem test_at_five :
    ¬ SimpleSquare (theta + theta^2) ∧ ¬ SimpleSquare (theta - theta^2) := by
  obtain ⟨a,ea,ra,_⟩ := lift_unique (p := 5) 2 (by decide) (by decide)
  obtain ⟨b,eb,rb,_⟩ := lift_unique (p := 5) 3 (by decide) (by decide)
  obtain ⟨f,hf⟩ := lift_embedding ea
  obtain ⟨g,hg⟩ := lift_embedding eb
  constructor
  · apply local_obstruction _ f g ((a+a^2)*(b+b^2))
    · rw [map_add,map_add,map_pow,map_pow,hf,hg,coe_mul,coe_add,coe_add,coe_pow,coe_pow]
    · rw [map_mul,map_add,map_add,map_pow,map_pow,ra,rb]; decide
  · apply local_obstruction _ f g ((a-a^2)*(b-b^2))
    · rw [map_sub,map_sub,map_pow,map_pow,hf,hg,coe_mul,coe_sub,coe_sub,coe_pow,coe_pow]
    · rw [map_mul,map_sub,map_sub,map_pow,map_pow,ra,rb]; decide

theorem theta_ne : theta ≠ 0 := by
  intro e
  have h := theta_root
  rw [e] at h
  norm_num [qval] at h

def alpha : K := theta⁻¹

theorem alpha_eq : 9*alpha^4 - 22*alpha^3 + 15*alpha^2 - 2*alpha + 1 = 0 := by
  have e := theta_root
  unfold qval at e
  unfold alpha
  field_simp [theta_ne]
  linear_combination theta^6 * e

theorem alpha_obstructions :
    ¬ SimpleSquare (alpha+1) ∧ ¬ SimpleSquare (alpha-1) ∧ ¬ SimpleSquare (2-2*alpha) := by
  have hp : ¬ SimpleSquare (alpha+1) := by
    intro h
    apply test_at_five.1
    rw [show theta+theta^2 = (alpha+1)*theta^2 by unfold alpha; field_simp [theta_ne]; ring]
    exact h.mul (simple_sq theta)
  have hm : ¬ SimpleSquare (alpha-1) := by
    intro h
    apply test_at_five.2
    rw [show theta-theta^2 = (alpha-1)*theta^2 by unfold alpha; field_simp [theta_ne]; ring]
    exact h.mul (simple_sq theta)
  refine ⟨hp,hm,fun h => hm ?_⟩
  rw [show alpha-1 = (2-2*alpha)/((-2:ℚ):K) by push_cast; ring]
  exact h.div (simple_rat _)

end ECPoints.Example
#print axioms ECPoints.Example.alpha_obstructions
