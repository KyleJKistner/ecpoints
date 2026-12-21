import ECPoints.QuarticLineLocal

/-!
# The same pair of local tests for all congruent lines
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ECPoints.Lines.Line
open PadicInt
open Example (SimpleSquare simple_rat)
variable (l : Line)

theorem roots_five :
    ∃ a b : ℤ_[5], l.value a = 0 ∧ l.value b = 0 ∧ toZMod a = 2 ∧ toZMod b = 3 := by
  obtain ⟨s,t,u,v⟩ := l.reductions (by decide : (715:ZMod 5) = 0)
  obtain ⟨a,ha,ra,_⟩ := l.lift_unique (p := 5) 2
    (by rw [value,s,t,u,v]; decide) (by rw [deriv,s,t,u]; decide)
  obtain ⟨b,hb,rb,_⟩ := l.lift_unique (p := 5) 3
    (by rw [value,s,t,u,v]; decide) (by rw [deriv,s,t,u]; decide)
  exact ⟨a,b,ha,hb,by simpa using ra,by simpa using rb⟩

theorem linear_test (i j : ℤ)
    (h : ∀ z : ZMod 5, z^2 ≠ (i*2+j)*(i*3+j)) :
    ¬ SimpleSquare (i*l.theta + j) := by
  obtain ⟨a,b,ha,hb,ra,rb⟩ := l.roots_five
  obtain ⟨f,hf⟩ := l.lift_embedding ha
  obtain ⟨g,hg⟩ := l.lift_embedding hb
  apply Example.local_obstruction _ f g ((i*a+j)*(i*b+j))
  · simp [hf,hg]
  · simpa only [map_mul,map_add,map_intCast,ra,rb] using h

theorem linear_nonzero (i j : ℤ)
    (h : (i:ZMod 5)*2+j ≠ 0) :
    (i:l.K)*l.theta+j ≠ 0 := by
  intro e
  obtain ⟨a,_,ha,_,ra,_⟩ := l.roots_five
  obtain ⟨f,hf⟩ := l.lift_embedding ha
  have h' : (i:ℤ_[5])*a + j = 0 := by
    apply PadicInt.ext
    simpa [hf] using congrArg f e
  apply h
  simpa [ra] using congrArg toZMod h'

theorem A_ne : (l.A : l.K) ≠ 0 := by
  intro e
  have f : l.A = 0 := by exact_mod_cast e
  have h := (l.residues (by decide : (715:ZMod 5) = 0)).2.2.2
  rw [f, Int.cast_zero] at h
  exact (by decide : (0:ZMod 5) ≠ 3) h

theorem v_ne : (l.v : l.K) ≠ 0 := by
  intro e
  have f : l.v = 0 := by exact_mod_cast e
  have h := (l.residues (by decide : (715:ZMod 5) = 0)).2.1
  rw [f, Int.cast_zero] at h
  exact zero_ne_one h

def x : l.K := l.theta / l.A^2
def y : l.K := (l.u*l.x-l.w)/l.v

theorem theta_eq : (l.A:l.K)^2 * l.x = l.theta := by
  unfold x
  exact mul_div_cancel₀ _ (pow_ne_zero _ l.A_ne)

theorem y_eq : (l.v:l.K)*l.y = l.u*l.x-l.w := by
  unfold y
  exact mul_div_cancel₀ _ l.v_ne

theorem different : l.x ≠ l.y := by
  obtain ⟨r,s,t,a⟩ := l.residues (by decide : (715:ZMod 5) = 0)
  intro h
  apply l.linear_nonzero (l.v-l.u) (l.w*l.A^2)
    (by push_cast; rw [r,s,t,a]; decide)
  push_cast
  rw [← l.theta_eq]
  have e := l.y_eq
  rw [← h] at e
  linear_combination (l.A:l.K)^2 * e

theorem simple_int (n : ℤ) : SimpleSquare (n : l.K) := by
  simpa using (simple_rat (L := l.K) (n:ℚ))

theorem obstructions :
    ¬ SimpleSquare (l.x+1) ∧ ¬ SimpleSquare l.y ∧ ¬ SimpleSquare (1-l.x-l.y) := by
  obtain ⟨r,s,t,a⟩ := l.residues (by decide : (715:ZMod 5) = 0)
  have h : SimpleSquare ((l.v:l.K)*l.A^2) := (l.simple_int _).mul (Example.simple_sq _)
  refine ⟨fun e => ?_,fun e => ?_,fun e => ?_⟩
  · apply l.linear_test 1 (l.A^2) (by push_cast; rw [a]; decide +kernel)
    convert (Example.simple_sq (l.A:l.K)).mul e using 1
    push_cast
    rw [← l.theta_eq]
    ring
  · apply l.linear_test l.u (-l.w*l.A^2) (by push_cast; rw [r,t,a]; decide +kernel)
    convert h.mul e using 1
    push_cast
    rw [← l.theta_eq]
    linear_combination -(l.A:l.K)^2 * l.y_eq
  · apply l.linear_test (-(l.u+l.v)) ((l.v+l.w)*l.A^2)
      (by push_cast; rw [r,s,t,a]; decide +kernel)
    convert h.mul e using 1
    push_cast
    rw [← l.theta_eq]
    linear_combination (l.A:l.K)^2 * l.y_eq

end ECPoints.Lines.Line
#print axioms ECPoints.Lines.Line.obstructions
