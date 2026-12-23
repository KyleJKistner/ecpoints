import MRField.Release.ScoutStep

/-!
# One integer controls all the finite radicals

Use the inverse of the rational form only once, to realize a positive
multiple of every integral coordinate as evaluation at an integral period.
The multiplier is independent of the torsion order, prime and local field.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
namespace MRScout.Index
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp
open OAI.NumberTheory.Transcendence.Analytic
open MRScout.Abelian
open scoped Classical
attribute [local instance] MRScout.Analytic.exponential MRScout.Analytic.algebraize
variable {S : Scheme.{0}} {G : AGp S} {s : S.pt ℂ} (P : G.Riemann s)

theorem integral_dual (ha : G.AbVar) {I : Type} [Fintype I]
    (m : G.Mark s I) (hi : m.Integral) (j : I) :
    ∃ d : ℕ, 0 < d ∧ ∃ v : G.lattice s, ∀ w : G.lattice s,
      P.intForm v w = (d : ℤ) * (m.int hi).symm w j := by
  let : FiniteDimensional ℚ (G.latticeQ s) := Module.Finite.equiv m.rat
  let c : Module.Dual ℚ (G.latticeQ s) := (LinearMap.proj j).comp m.rat.symm.toLinearMap
  let x := (LinearMap.BilinForm.toDual P.ratForm (P.ratForm_nondegenerate ha)).symm c
  have eq (w : G.lattice s) : P.ratForm x (G.incQ s w) = ((m.int hi).symm w j : ℚ) := by
    rw [show P.ratForm x (G.incQ s w) = c (G.incQ s w) from
      LinearMap.BilinForm.apply_toDual_symm_apply c _]
    change m.rat.symm (G.incQ s w) j = _
    apply Rat.cast_injective (α := ℝ)
    rw [m.rat_symm_apply, Rat.cast_intCast, m.int_symm_apply]
    rfl
  obtain ⟨d,hd,hv⟩ := mem_latticeQ.mp x.property
  let v : G.lattice s := ⟨d • x.val,hv⟩
  have ex : G.incQ s v = d • x := Subtype.ext rfl
  refine ⟨d,hd,v,fun w => ?_⟩
  apply Int.cast_injective (α := ℚ)
  rw [← P.ratForm_incQ, ex,map_nsmul,LinearMap.smul_apply,eq,nsmul_eq_mul,
    Int.cast_mul,Int.cast_natCast]

theorem divisibility {n : ℕ} (hn : 0 < n) (v w : G.lattice s)
    (h : P.cyclo n v w = 1) : (n : ℤ) ∣ P.intForm v w := by
  obtain ⟨a,ha⟩ : ∃ a : ℤ, (P.intForm v w : ℂ) * (tatePeriod / n) =
      a * tatePeriod := Complex.exp_eq_one_iff.mp h
  refine ⟨a,?_⟩
  apply Int.cast_injective (α := ℂ)
  rw [Int.cast_mul,Int.cast_natCast]
  apply mul_right_cancel₀ tatePeriod_ne_zero
  rw [mul_assoc,← ha]
  have h₀ : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

theorem bounded (ha : G.AbVar) :
    ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, 0 < n → ∀ w : G.lattice s,
      (∀ v, P.cyclo n v w = 1) → d • divide n w = 0 := by
  obtain ⟨m,hi⟩ := ha.exists_mark s
  choose f hf a ha' using integral_dual P ha m hi
  let d := ∏ i, f i
  refine ⟨d,Finset.prod_pos (fun i _ => hf i),?_⟩
  intro n hn w q
  have hv : ∀ i, (n : ℤ) ∣ (d : ℤ) * (m.int hi).symm w i := by
    intro i
    have h : f i ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    refine (divisibility P hn _ _ (q (a i))).trans ?_
    rw [ha']
    exact mul_dvd_mul_right (Int.natCast_dvd_natCast.mpr h) _
  choose u hu using hv
  change d • (Division.point n) w = 0
  rw [← map_nsmul]
  apply (Division.kernel hn _).mpr
  refine ⟨m.int hi u,(m.int hi).symm.injective ?_⟩
  rw [map_nsmul,map_nsmul,LinearEquiv.symm_apply_apply]
  funext i
  simpa only [Pi.smul_apply,nsmul_eq_mul] using hu i

end MRScout.Index
#print axioms MRScout.Index.bounded
