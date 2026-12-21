import ECPoints.QuarticLines

/-!
# Local embeddings for every congruent line
-/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 5800
noncomputable section
namespace ECPoints.Lines.Line
open Polynomial Module PadicInt
variable (l : Line) {p : ℕ} [Fact p.Prime]

theorem lift_unique (a : ℕ) (h : l.value (a:ZMod p) = 0) (hd : l.deriv (a:ZMod p) ≠ 0) :
    ∃ z : ℤ_[p], l.value z = 0 ∧ toZMod z = a ∧
       ∀ z' : ℤ_[p], l.value z' = 0 → toZMod z' = a → z' = z := by
  have hn : ‖(l.poly ℤ_[p]).eval (a:ℤ_[p])‖ < 1 := by
    rw [l.eval,Example.small_iff,l.value_map,map_natCast]
    exact h
  have hu : ‖(l.poly ℤ_[p]).derivative.eval (a:ℤ_[p])‖ = 1 := by
    apply Example.unit_of_residue
    rw [l.deriv_eval]
    rwa [l.deriv_map,map_natCast]
  have hl : ‖(l.poly ℤ_[p]).eval (a:ℤ_[p])‖ < ‖(l.poly ℤ_[p]).derivative.eval (a:ℤ_[p])‖ ^ 2 := by
    rwa [hu,one_pow]
  obtain ⟨z,e,c,_,uni⟩ := hensels_lemma hl
  rw [l.eval] at e
  rw [hu,Example.small_iff,map_sub,map_natCast,sub_eq_zero] at c
  refine ⟨z,e,c,fun w ew cw => uni w ?_ ?_⟩
  · rwa [l.eval]
  · rwa [hu,Example.small_iff,map_sub,map_natCast,sub_eq_zero]

theorem lift_embedding {z : ℤ_[p]} (hz : l.value z = 0) :
    ∃ f : l.K →ₐ[ℚ] ℚ_[p], f l.theta = (z:ℚ_[p]) := by
  have h : aeval (z:ℚ_[p]) (l.poly ℚ) = 0 := by
    rw [l.ae,← PadicInt.algebraMap_apply,← l.value_map,hz,map_zero]
  exact ⟨AdjoinRoot.liftHom _ _ h, AdjoinRoot.liftHom_root _ h⟩

theorem unique_eleven :
    ∃ f : l.K →ₐ[ℚ] ℚ_[11], ∀ g : l.K →ₐ[ℚ] ℚ_[11], g = f := by
  obtain ⟨a,b,c,d⟩ := l.reductions (by decide : (715:ZMod 11) = 0)
  have r : l.value (4:ZMod 11) = 0 := by rw [value,a,b,c,d]; decide
  have s : l.deriv (4:ZMod 11) ≠ 0 := by unfold deriv; rw [a,b,c]; decide
  obtain ⟨z,hz,_,uniq⟩ := l.lift_unique (p := 11) 4 (by simpa using r) (by simpa using s)
  obtain ⟨f,hf⟩ := l.lift_embedding hz
  refine ⟨f,fun g => AdjoinRoot.algHom_ext ?_⟩
  change g l.theta = f l.theta
  have hq : l.value (g l.theta) = 0 := by
    rw [show l.value (g l.theta) = g (l.value l.theta) from by simp [value,map_ofNat],l.theta_root,map_zero]
  have hint : IsIntegral ℤ_[11] (g l.theta) := by
    exact ⟨l.poly _,l.monic _,by rw [eval₂_eq_eval_map,l.poly_map,l.eval]; exact hq⟩
  obtain ⟨w,hw⟩ := (isIntegrallyClosed_iff ℚ_[11]).mp (inferInstance : IsIntegrallyClosed ℤ_[11]) hint
  have e : l.value w = 0 := by
    apply (IsFractionRing.injective ℤ_[11] ℚ_[11])
    rw [l.value_map,hw,hq,map_zero]
  have one : ∀ t : ZMod 11, l.value t = 0 → t = 4 := by
    simp only [value,a,b,c,d]
    decide +kernel
  have e' := one (toZMod w) (by rw [← l.value_map,e,map_zero])
  rw [hf,← hw,uniq w e e']
  rfl

instance : Descent.RationalSquares l.K :=
  ⟨Example.rational_of_unique l.degree_four l.unique_eleven⟩

end ECPoints.Lines.Line
#print axioms ECPoints.Lines.Line.unique_eleven
